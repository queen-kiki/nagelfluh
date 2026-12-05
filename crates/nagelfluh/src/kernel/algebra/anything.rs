//! The atom "anything": as a type, every run of atoms of any length on any level, like a
//! universe without a level. It is the domain of a function written without one, `x => e`,
//! which takes whatever it is given and is checked where it is called. It has no level, so it
//! lifts to itself and is on no level. Knows no other kind of atom.

use std::fmt::{self, Formatter};

use crate::kernel::term::{Symbol, Term};

/// The symbol of "anything".
#[derive(PartialEq, Clone, Debug)]
pub struct Anything;

impl Symbol for Anything {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("Any")
    }

    /// Every run, whatever its atoms.
    fn covers_run(&self, _: &(), _run: &[Term]) -> bool {
        true
    }
}

/// "anything".
pub fn anything() -> Term {
    Term::new(Anything, ())
}
