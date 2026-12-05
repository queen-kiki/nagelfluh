//! Single-atom top types: `Atom` (any single atom on any level) and `Atom@n` (any single atom on
//! level `n`). With `Repeated` (`T*`) they make `Any` (`Atom*`) and the universes `Atom@(n+1)*`,
//! matching `ReducedCore.lean`.

use std::{
    collections::BTreeSet,
    fmt::{self, Formatter},
};

use crate::kernel::term::{Symbol, Term};

/// The symbol of a single-atom top type: `Atom` (`level: None`) or `Atom@n` (`level: Some(n)`).
#[derive(PartialEq, Eq, Clone, Debug)]
pub struct Atom {
    pub level: Option<u32>,
}

impl Symbol for Atom {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        match self.level {
            None => f.write_str("Atom"),
            Some(level) => write!(f, "Atom@{level}"),
        }
    }

    fn lift(&self, _: &()) -> Option<Term> {
        self.level.map(|level| atom_at(level + 1))
    }

    /// `Atom`, on no level, is its own lower, as it is its own lift.
    fn lower(&self, _: &()) -> Option<Term> {
        match self.level {
            None => Some(atom_any()),
            Some(level) => Some(atom_at(level.checked_sub(1)?)),
        }
    }

    fn holds(&self, _: &(), other: &Term) -> bool {
        match self.level {
            None => true,
            Some(level) => other.on_level(level),
        }
    }

    fn on_level(&self, _: &(), level: u32) -> bool {
        self.level == Some(level)
    }

    fn levels(&self, _: &(), into: &mut BTreeSet<u32>) {
        if let Some(level) = self.level {
            into.insert(level);
        }
    }
}

/// `Atom`: covers any single atom on any level.
pub fn atom_any() -> Term {
    Term::new(Atom { level: None }, ())
}

/// `Atom@level`: covers any single atom on `level`.
pub fn atom_at(level: u32) -> Term {
    Term::new(Atom { level: Some(level) }, ())
}
