//! The box `{t}` (SPEC section 6): one atom, whatever is inside. A box node holds one
//! alternative, a flat tuple of atoms, possibly empty; `boxed` passes sums through, so
//! `{a | b}` is `{a} | {b}` and `{!}` is `!`. Knows the alternatives view and the fitting part
//! of a word, no kind of atom.

use std::{
    collections::BTreeSet,
    fmt::{self, Formatter},
};

use crate::kernel::{
    alternatives::{AlgebraError, Former, alternatives, covers, from_alternatives, push_new},
    fitting::{AtomPart, WordPart, word_part},
    term::{Symbol, Term},
};

/// The symbol of a box around one alternative.
#[derive(PartialEq, Clone, Debug)]
pub struct Boxed;

impl Symbol for Boxed {
    type Children = Vec<Term>;

    /// `{a, b}`; the empty box is `{}`.
    fn display(&self, atoms: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("{")?;
        for (position, atom) in atoms.iter().enumerate() {
            if position > 0 {
                f.write_str(", ")?;
            }
            write!(f, "{atom}")?;
        }
        f.write_str("}")
    }

    /// `lift {a} = {lift a}` [4.6].
    fn lift(&self, atoms: &Vec<Term>) -> Option<Term> {
        Some(Term::new(
            Boxed,
            atoms.iter().map(Term::lift_atom).collect(),
        ))
    }

    fn lower(&self, atoms: &Vec<Term>) -> Option<Term> {
        let lowered = atoms
            .iter()
            .map(Term::lower_atom)
            .collect::<Option<Vec<_>>>()?;
        Some(Term::new(Boxed, lowered))
    }

    /// Against a box: the boxes of the part of this content within the domain's content
    /// (`word_part`). Against any other atom: nothing.
    fn part_within(&self, atoms: &Vec<Term>, domain: &Term) -> AtomPart {
        let Some((Boxed, inside)) = domain.get::<Boxed>() else {
            return AtomPart::Disjoint;
        };
        match word_part(atoms, inside) {
            WordPart::Words(words) => {
                AtomPart::Parts(words.into_iter().map(|w| Term::new(Boxed, w)).collect())
            }
            WordPart::Unknown => AtomPart::Unknown,
        }
    }

    /// When everything it holds is; the empty box is on every level.
    fn on_level(&self, atoms: &Vec<Term>, level: u32) -> bool {
        atoms.iter().all(|atom| atom.on_level(level))
    }

    /// When every atom inside is: a box may hold a universe, whose empty run is on every level.
    fn level_pure(&self, atoms: &Vec<Term>) -> bool {
        atoms.iter().all(Term::level_pure)
    }

    fn levels(&self, atoms: &Vec<Term>, into: &mut BTreeSet<u32>) {
        for atom in atoms {
            atom.levels(into);
        }
    }

    /// `{a} within {A}` exactly when `a within A` [6.2].
    fn holds(&self, atoms: &Vec<Term>, other: &Term) -> bool {
        other
            .get::<Boxed>()
            .is_some_and(|(Boxed, inside)| covers(atoms, inside))
    }
}

/// `{term}`: one box per alternative of `term`.
pub fn boxed(term: &Term) -> Result<Term, AlgebraError> {
    let mut words = Vec::new();
    for (part, word) in alternatives(term).into_iter().enumerate() {
        push_new(
            &mut words,
            vec![Term::new(Boxed, word)],
            Former::Box { part },
        )?;
    }
    Ok(from_alternatives(words))
}

/// `unbox term`: the content of every single-box alternative of `term`, summed; non-boxes give `!`.
pub fn unbox(term: &Term) -> Result<Term, AlgebraError> {
    let mut words = Vec::new();
    for (part, word) in alternatives(term).into_iter().enumerate() {
        if let [atom] = word.as_slice()
            && let Some((Boxed, inside)) = atom.get::<Boxed>()
        {
            push_new(&mut words, inside.clone(), Former::Box { part })?;
        }
    }
    Ok(from_alternatives(words))
}

/// The `unbox` function atom: eliminates one layer of `{·}`.
#[derive(PartialEq, Clone, Debug)]
pub struct Unbox;

impl Symbol for Unbox {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("unbox")
    }
}

/// `unbox`, as a function atom.
pub fn unbox_fn() -> Term {
    Term::new(Unbox, ())
}
