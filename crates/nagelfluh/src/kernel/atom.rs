//! Numbers and string literals.

use std::fmt::{self, Formatter};

use super::term::Symbol;

#[derive(PartialEq, Clone, Debug)]
pub struct Int(pub i64);

impl Symbol for Int {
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

/// A number with a fractional part, as the shader computes it: 32 bits.
#[derive(PartialEq, Clone, Debug)]
pub struct Float(pub f32);

impl Symbol for Float {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.0)
    }
}
