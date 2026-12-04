//! A hole, `_`: an input not connected yet. It checks against any type and the checker keeps
//! the type expected of it, so an incomplete program can still be checked and shown in the
//! editor; it has no value, and a program with holes is not lowered. Knows the kernel.

use std::{
    fmt::{self, Formatter},
    ops::Range,
};

use crate::kernel::{Checker, Hint, Symbol, Term, TypeError};

/// How a hole is written.
pub const HOLE: &str = "_";

#[derive(Clone, Debug, PartialEq)]
pub struct Hole(pub Hint);

impl Symbol for Hole {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{HOLE}")
    }

    fn infer(&self, _: &(), cx: &mut Checker) -> Result<Term, TypeError> {
        Err(cx.error("an open input needs its type from where it is used".into()))
    }

    fn check(&self, _: &(), expected: &Term, cx: &mut Checker) -> Result<(), TypeError> {
        cx.open(self.0.span.clone(), expected);
        Ok(())
    }

    fn span(&self) -> Option<Range<usize>> {
        self.0.span.clone()
    }
}
