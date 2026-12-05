//! The alternatives of a term: the one view of a normal form that everything else reads (SPEC
//! section 1). A term in normal form is a sum of alternatives, each a flat tuple of atoms; any
//! node that is neither a `Tuple` nor a `Sum` is an atom. Here too: when one alternative is
//! covered by another, `within` and `same` (SPEC section 3), and the bound on the size of a
//! normal form. Knows the two formers `Tuple` and `Sum`, no kind of atom.

use crate::kernel::{sum::Sum, term::Term, tuple::Tuple};

/// The most alternatives a normal form may have. Distribution multiplies their number, so this
/// bounds the work and memory of building one term.
pub const MAX_ALTERNATIVES: usize = 1024;

/// The former whose result grew too large, and which of its parts did it (counted from 0).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Former {
    Tuple {
        part: usize,
    },
    Sum {
        part: usize,
    },
    /// In `Lift`, `Box`, `Project` and `Get`, `part` counts the alternatives of the argument.
    Lift {
        part: usize,
    },
    Box {
        part: usize,
    },
    Project {
        part: usize,
    },
    Get {
        part: usize,
    },
    /// In `Fit`, `part` counts the alternatives of the argument.
    Fit {
        part: usize,
    },
}

impl std::fmt::Display for Former {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Former::Tuple { part } => write!(f, "tuple at part {part}"),
            Former::Sum { part } => write!(f, "sum at part {part}"),
            Former::Lift { part } => write!(f, "lift at alternative {part}"),
            Former::Box { part } => write!(f, "box at alternative {part}"),
            Former::Project { part } => write!(f, "projection at alternative {part}"),
            Former::Get { part } => write!(f, "label lookup at alternative {part}"),
            Former::Fit { part } => write!(f, "fitting part at alternative {part}"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum AlgebraError {
    #[error("{at} has more than {limit} alternatives")]
    TooManyAlternatives { at: Former, limit: usize },
    /// A universe stands for runs of any length, so the positions and boxes it covers are not
    /// known; `at` names the alternative of the argument that held it.
    #[error("{at} meets a universe and cannot be exact")]
    MeetsUniverse { at: Former },
}

/// One alternative: a flat sequence of atoms.
pub type Alternative = Vec<Term>;

/// The alternatives of `term`, in the order its sum keeps them.
pub fn alternatives(term: &Term) -> Vec<Alternative> {
    if let Some((Sum, alternatives)) = term.get::<Sum>() {
        return alternatives.iter().map(atoms).collect();
    }
    vec![atoms(term)]
}

/// The atoms of one alternative: a tuple's, or the term itself as one atom.
fn atoms(term: &Term) -> Alternative {
    match term.get::<Tuple>() {
        Some((Tuple, atoms)) => atoms.clone(),
        None => vec![term.clone()],
    }
}

/// Whether the alternative `wider` covers `narrower`: every tuple `narrower` stands for is one
/// `wider` stands for. The atoms of `narrower` are divided into consecutive runs, one per atom
/// of `wider`, and each atom covers its run (`atom_covers`). Tries every division, bounded by
/// the lengths: `reach[j]` says whether the atoms of `wider` so far cover `narrower[..j]`.
pub fn covers(wider: &[Term], narrower: &[Term]) -> bool {
    let mut reach = vec![false; narrower.len() + 1];
    reach[0] = true;
    for atom in wider {
        let mut next = vec![false; narrower.len() + 1];
        for start in (0..=narrower.len()).filter(|&start| reach[start]) {
            for end in start..=narrower.len() {
                if !next[end] && atom_covers(atom, &narrower[start..end]) {
                    next[end] = true;
                }
            }
        }
        reach = next;
    }
    reach[narrower.len()]
}

/// One atom of a wider alternative against a run of the narrower one: a single atom it equals
/// or holds (`Term::holds`: a base type its literals, a box a narrower box), or a run it covers
/// as a whole (`Term::covers_run`: a universe).
fn atom_covers(wider: &Term, run: &[Term]) -> bool {
    match run {
        [single] if single == wider || wider.holds(single) => true,
        _ => wider.covers_run(run),
    }
}

/// `a within b`: every alternative of `a` is covered by some alternative of `b`.
pub fn within(a: &Term, b: &Term) -> bool {
    let wider = alternatives(b);
    alternatives(a)
        .iter()
        .all(|narrower| wider.iter().any(|w| covers(w, narrower)))
}

/// Equality of meaning: `within` both ways. Independent of the order of a sum, unlike `==`.
pub fn same(a: &Term, b: &Term) -> bool {
    within(a, b) && within(b, a)
}

/// Adds `word` to `words` unless one there covers it. Those `word` covers leave; `word` takes the
/// place of the first of them, else goes last. Past `MAX_ALTERNATIVES` an error at `at`.
pub(in crate::kernel) fn push_new(
    words: &mut Vec<Alternative>,
    word: Alternative,
    at: Former,
) -> Result<(), AlgebraError> {
    if words.iter().any(|w| covers(w, &word)) {
        return Ok(());
    }
    if let Some(first) = words.iter().position(|w| covers(&word, w)) {
        words.retain(|w| !covers(&word, w));
        words.insert(first.min(words.len()), word);
        return Ok(());
    }
    if words.len() == MAX_ALTERNATIVES {
        return Err(AlgebraError::TooManyAlternatives {
            at,
            limit: MAX_ALTERNATIVES,
        });
    }
    words.push(word);
    Ok(())
}

/// The normal form with these alternatives, none covered by another: one alternative is itself,
/// one atom is the atom.
pub(in crate::kernel) fn from_alternatives(mut words: Vec<Alternative>) -> Term {
    if words.len() == 1 {
        return alternative(words.remove(0));
    }
    Term::new(Sum, words.into_iter().map(alternative).collect())
}

fn alternative(mut atoms: Alternative) -> Term {
    if atoms.len() == 1 {
        return atoms.remove(0);
    }
    Term::new(Tuple, atoms)
}
