//! The part of an argument that fits a domain (SPEC section 10, `Term.beta`): the largest `P`
//! within the argument `X` whose lift is within the domain `D`, which sits one level above `X`.
//! In the model an intersection. Computed per alternative `u` of `X` and `d` of `D`:
//!
//! 1. `d` covers `lift u`: all of `u`.
//! 2. `lift u` covers `d`: `d` one level down, when every atom of `u` is the one value below its
//!    lift (`lift_is_own`; not an unknown, which asks `part_within` in rule 3).
//!    A domain alternative that is one universe, not covering the argument's: nothing, or `()`
//!    when the argument is made of universes (`against_universe`).
//!    A universe of the argument whose level the domain alternative does not reach stands for
//!    its empty run only (`universes_as_empty_runs`).
//! 3. Same length, no atom covering runs: position by position, the narrower of the two atoms
//!    on the argument's level (`atom_part`); an atom that neither equals nor holds the other asks
//!    the argument's atom (`Symbol::part_within`: a box against a box, a function against a
//!    function).
//! 4. Otherwise, when an atom covers runs (a universe that would have to be divided) or an atom
//!    cannot say: the part is unknown. `u` is then kept whole and the result is marked inexact;
//!    a larger argument keeps "bigger in, bigger out" and checking sound, and nothing that could
//!    fit is dropped.
//!
//! In rules 2 and 3 a piece of the domain is covered or held by a lifted atom, so it sits on
//! level 1 or above and has a `lower`; where `lower` gives nothing anyway, rule 4 applies.
//! Knows the alternatives view and the hooks `lift`, `lower`, `holds`, `covers_run`,
//! `part_within`; of the kinds of atom holes (all of the argument, whatever the domain), boxes (`level_pure`), universes (`against_universe`) and
//! run types (`each_atom_within`).

use crate::kernel::{
    alternatives::{
        AlgebraError, Alternative, Former, alternatives, covers, from_alternatives, push_new,
    },
    boxed::Boxed,
    hole::Hole,
    lift::lower_normal_form,
    repeated::Repeated,
    term::Term,
    universe::Universe,
};

/// The part of one argument atom within one domain atom.
#[derive(Debug, Clone, PartialEq)]
pub enum AtomPart {
    /// No lift of a value of the atom is in the domain atom.
    Disjoint,
    /// The part: a sum of these atoms, on the argument's level.
    Parts(Vec<Term>),
    /// The kernel cannot compute it.
    Unknown,
}

/// The part of one argument alternative within one domain alternative.
#[derive(Debug, Clone, PartialEq)]
pub enum WordPart {
    /// The part: these alternatives; none when they share nothing.
    Words(Vec<Alternative>),
    Unknown,
}

/// The fitting part of an argument, and whether it is exact. When not exact, some alternative
/// whose part is unknown was kept whole: the part is then larger than the model's.
#[derive(Debug, Clone, PartialEq)]
pub struct Part {
    pub term: Term,
    pub exact: bool,
}

/// The part of `argument` that fits `domain`.
pub fn part(argument: &Term, domain: &Term) -> Result<Part, AlgebraError> {
    let domain = alternatives(domain);
    let mut words = Vec::new();
    let mut exact = true;
    for (position, word) in alternatives(argument).into_iter().enumerate() {
        let at = || Former::Fit { part: position };
        if let [atom] = word.as_slice()
            && let Some((hole, ())) = atom.get::<Hole>()
        {
            let whole = from_alternatives(domain.clone());
            hole.expects(&whole);
            for filled in hole_filled(hole, word.clone(), &whole) {
                push_new(&mut words, filled, at())?;
            }
            continue;
        }
        for piece in &domain {
            match word_part(&word, piece) {
                WordPart::Words(found) => {
                    for w in found {
                        push_new(&mut words, w, at())?;
                    }
                }
                WordPart::Unknown => {
                    exact = false;
                    push_new(&mut words, word.clone(), at())?;
                }
            }
        }
    }
    Ok(Part {
        term: from_alternatives(words),
        exact,
    })
}

/// The part of the argument alternative `word` within the domain alternative `piece`.
pub(in crate::kernel) fn word_part(word: &[Term], piece: &[Term]) -> WordPart {
    let lifted: Alternative = word.iter().map(Term::lift_atom).collect();
    if covers(piece, &lifted) {
        return WordPart::Words(vec![word.to_vec()]);
    }
    if covers(&lifted, piece) && word.iter().all(lift_is_own) {
        return match piece.iter().map(Term::lower_atom).collect() {
            Some(lowered) => WordPart::Words(vec![lowered]),
            None => WordPart::Unknown,
        };
    }
    if let [run_type] = piece
        && let Some((Repeated, content)) = run_type.get::<Repeated>()
    {
        return each_atom_within(word, content);
    }
    if let [universe] = piece
        && covers_runs(universe)
        && let Some(found) = against_universe(word, &lifted, universe)
    {
        return found;
    }
    if let Some(found) = universes_as_empty_runs(word, &lifted, piece) {
        return found;
    }
    if lifted.iter().chain(piece).any(covers_runs) {
        return WordPart::Unknown;
    }
    if word.len() != piece.len() {
        return WordPart::Words(Vec::new());
    }
    position_by_position(word, piece)
}

/// An argument alternative, not covered, against a domain that is one run type `T*`: every
/// choice of one part per atom, each atom's part within `T`.
fn each_atom_within(word: &[Term], content: &Term) -> WordPart {
    let mut words: Vec<Alternative> = vec![Vec::new()];
    for atom in word {
        let found = match part(atom, content) {
            Ok(found) if found.exact => found.term,
            _ => return WordPart::Unknown,
        };
        let parts = alternatives(&found);
        if parts.is_empty() {
            return WordPart::Words(Vec::new());
        }
        words = words
            .iter()
            .flat_map(|w| parts.iter().map(move |p| [w.as_slice(), p].concat()))
            .collect();
    }
    WordPart::Words(words)
}

/// An atom that covers the run of length 0 covers runs of other lengths too (a universe), so
/// the positions of a word holding it are not fixed.
/// What a hole is as an argument of `domain`: when checking, the values of the domain, one level
/// down, so the check goes on with the type expected there; a domain of runs, or in a run on
/// values, the hole itself.
fn hole_filled(hole: &Hole, word: Alternative, domain: &Term) -> Vec<Alternative> {
    let lowered = (hole.up > 0)
        .then(|| lower_normal_form(domain))
        .flatten()
        .map(|lowered| alternatives(&lowered))
        .filter(|words| !words.is_empty() && !words.iter().flatten().any(covers_runs));
    lowered.unwrap_or_else(|| vec![word])
}

fn covers_runs(atom: &Term) -> bool {
    atom.covers_run(&[])
}

/// An atom whose values are all on a level or none are, so `on_level` decides a universe: an
/// atom that covers no runs, and for a box every atom inside likewise (a box may hold a
/// universe, whose empty run is on every level).
fn level_pure(atom: &Term) -> bool {
    match atom.get::<Boxed>() {
        Some((Boxed, inside)) => inside.iter().all(level_pure),
        None => !covers_runs(atom),
    }
}

/// An argument alternative, not covered, against a domain that is one universe `Univ n`. A
/// level-pure atom off level n + 1 has no value on it: nothing fits. A universe of the argument
/// off the level can only stand for its empty run: when every other atom is level-pure and on
/// the level, the part is the word without those universes. Else unknown (`None`).
fn against_universe(word: &[Term], lifted: &[Term], universe: &Term) -> Option<WordPart> {
    let (Universe { index }, ()) = universe.get::<Universe>()?;
    let level = index + 1;
    if lifted
        .iter()
        .any(|atom| level_pure(atom) && !atom.on_level(level))
    {
        return Some(WordPart::Words(Vec::new()));
    }
    let mut rest = Vec::new();
    for (atom, lifted) in word.iter().zip(lifted) {
        if covers_runs(lifted) && !lifted.on_level(level) {
            continue;
        }
        if !level_pure(lifted) {
            return None;
        }
        rest.push(atom.clone());
    }
    Some(WordPart::Words(vec![rest]))
}

/// A universe of the argument whose level no atom of `piece` is on can only stand for its empty
/// run there, when `piece` covers no runs and is level-pure: the part is that of the word
/// without it. `None` when no universe can be dropped so.
fn universes_as_empty_runs(word: &[Term], lifted: &[Term], piece: &[Term]) -> Option<WordPart> {
    if !piece.iter().all(level_pure) {
        return None;
    }
    let empty_only = |atom: &Term| {
        atom.get::<Universe>()
            .is_some_and(|(u, ())| !piece.iter().any(|p| p.on_level(u.index + 1)))
    };
    if !lifted.iter().any(empty_only) {
        return None;
    }
    let rest: Alternative = word
        .iter()
        .zip(lifted)
        .filter(|(_, lifted)| !empty_only(lifted))
        .map(|(atom, _)| atom.clone())
        .collect();
    Some(word_part(&rest, piece))
}

/// Whether `atom` is the one value below its lift, so that a piece of its lift lowered is a
/// part of it. Not so for an unknown, whose lift is its whole type: whether its one value is in
/// a narrower domain is not known yet. An atom whose lift has no `lower` counts as its own: rule
/// 2 then gives unknown as it is.
fn lift_is_own(atom: &Term) -> bool {
    atom.lift_atom()
        .lower_atom()
        .is_none_or(|lowered| lowered == *atom)
}

/// Rule 3: every choice of one part atom per position.
fn position_by_position(word: &[Term], piece: &[Term]) -> WordPart {
    let mut words: Vec<Alternative> = vec![Vec::new()];
    for (atom, domain_atom) in word.iter().zip(piece) {
        let parts = match atom_part(atom, domain_atom) {
            AtomPart::Disjoint => return WordPart::Words(Vec::new()),
            AtomPart::Unknown => return WordPart::Unknown,
            AtomPart::Parts(parts) => parts,
        };
        words = words
            .iter()
            .flat_map(|w| {
                parts
                    .iter()
                    .map(move |p| [w.as_slice(), std::slice::from_ref(p)].concat())
            })
            .collect();
    }
    WordPart::Words(words)
}

/// The narrower of an argument atom and a domain atom, on the argument's level.
fn atom_part(atom: &Term, domain_atom: &Term) -> AtomPart {
    let lifted = atom.lift_atom();
    if lifted == *domain_atom || domain_atom.holds(&lifted) {
        return AtomPart::Parts(vec![atom.clone()]);
    }
    if lifted.holds(domain_atom) && lift_is_own(atom) {
        return match domain_atom.lower_atom() {
            Some(lowered) => AtomPart::Parts(vec![lowered]),
            None => AtomPart::Unknown,
        };
    }
    atom.part_within(domain_atom)
}
