//! Numbers and string literals.

use std::fmt::{self, Formatter};

use super::term::Symbol;

#[derive(PartialEq, Clone, Debug)]
pub struct Nat(pub i64);

impl Symbol for Nat {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// A string.
#[derive(PartialEq, Clone, Debug)]
pub struct Lit(pub String);

impl Symbol for Lit {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "\"{}\"", self.0)
    }
}
