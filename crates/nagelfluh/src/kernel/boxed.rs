//! The box `{t}` (SPEC section 6): one atom, whatever is inside. A box node holds one
//! alternative, a flat tuple of atoms, possibly empty; `boxed` passes sums through, so
//! `{a | b}` is `{a} | {b}` and `{!}` is `!`. Knows the alternatives view, no kind of atom.

use std::fmt::{self, Formatter};

use super::{
    alternatives::{AlgebraError, Former, alternatives, covers, from_alternatives, push_new},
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

    /// When everything it holds is; the empty box is on every level.
    fn on_level(&self, atoms: &Vec<Term>, level: u32) -> bool {
        atoms.iter().all(|atom| atom.on_level(level))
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
