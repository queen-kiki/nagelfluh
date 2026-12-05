//! The universe `Univ n` (SPEC section 7): every tuple, of any length, whose atoms are all on
//! level n + 1. So `e :: Univ n` exactly when every atom of `e` is on level n, and `Univ n`
//! itself, a sum of tuples on level n + 1, is on level n + 1: `Univ n :: Univ (n + 1)`.
//! Unlike other atoms it covers a run of atoms (`covers_run`), not one position. Knows no other
//! kind of atom: it asks each atom of a run whether it is on the level.

use std::{
    collections::BTreeSet,
    fmt::{self, Formatter},
};

use crate::kernel::term::{Symbol, Term};

/// The symbol of `Univ index`.
#[derive(PartialEq, Clone, Debug)]
pub struct Universe {
    pub index: u32,
}

impl Universe {
    /// The level of the atoms it holds, and its own.
    fn holds_level(&self) -> u32 {
        self.index + 1
    }
}

impl Symbol for Universe {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "Univ {}", self.index)
    }

    /// `lift (Univ n) = Univ (n + 1)`.
    fn lift(&self, _: &()) -> Option<Term> {
        Some(univ(self.index + 1))
    }

    fn lower(&self, _: &()) -> Option<Term> {
        Some(univ(self.index.checked_sub(1)?))
    }

    fn covers_run(&self, _: &(), run: &[Term]) -> bool {
        run.iter().all(|atom| atom.on_level(self.holds_level()))
    }

    fn on_level(&self, _: &(), level: u32) -> bool {
        level == self.holds_level()
    }

    fn levels(&self, _: &(), into: &mut BTreeSet<u32>) {
        into.insert(self.holds_level());
    }
}

/// `Univ index`.
pub fn univ(index: u32) -> Term {
    Term::new(Universe { index }, ())
}
