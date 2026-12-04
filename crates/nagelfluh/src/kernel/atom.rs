//! Numbers and string literals, with their types: an integer literal is a `Nat`, a float
//! literal a `Num 1`, a string a `Text`.

use std::fmt::{self, Formatter};

use super::{
    check::{Checker, TypeError},
    nat::nat_type,
    term::{Symbol, Term},
    tuple::num_type,
    universe::type_sort,
};

#[derive(PartialEq, Clone, Debug)]
pub struct Int(pub i64);

impl Symbol for Int {
    type Children = ();

    fn infer(&self, _: &(), _: &mut Checker) -> Result<Term, TypeError> {
        Ok(nat_type())
    }

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// A string.
#[derive(PartialEq, Clone, Debug)]
pub struct Lit(pub String);

impl Symbol for Lit {
    type Children = ();

    fn infer(&self, _: &(), _: &mut Checker) -> Result<Term, TypeError> {
        Ok(Term::new(TextType, ()))
    }

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "\"{}\"", self.0)
    }
}

/// A number with a fractional part, as the shader computes it: 32 bits.
#[derive(PartialEq, Clone, Debug)]
pub struct Float(pub f32);

impl Symbol for Float {
    type Children = ();

    fn infer(&self, _: &(), _: &mut Checker) -> Result<Term, TypeError> {
        Ok(num_type(1))
    }

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.0)
    }
}

/// The type of strings.
#[derive(PartialEq, Clone, Debug)]
pub struct TextType;

impl Symbol for TextType {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "Text")
    }

    fn infer(&self, _: &(), _: &mut Checker) -> Result<Term, TypeError> {
        Ok(type_sort())
    }
}
