//! Number literals, their base type `Num`, and its subtype `Int` covering whole literals.
//! Knows no arithmetic.

use std::{
    collections::BTreeSet,
    fmt::{self, Display, Formatter},
};

use crate::kernel::{
    literal::{Literal, LiteralKind, base_type, literal},
    term::{Symbol, Term},
    unknown::AsInput,
};

/// The level `Int` is written without `@n` at: the type of whole literals on level 0.
const INT_PLAIN_LEVEL: u32 = 1;

#[derive(PartialEq, Clone, Debug)]
pub struct Number;

/// A number as written. Two numbers are the same literal when their bit patterns are equal:
/// `0.0` and `-0.0` differ, a NaN equals itself.
#[derive(Clone, Copy, Debug)]
pub struct NumberValue(pub f64);

/// Whether `x` is a finite whole number (no fractional part).
pub fn is_whole(x: f64) -> bool {
    x.is_finite() && x.fract() == 0.0
}

impl PartialEq for NumberValue {
    fn eq(&self, other: &Self) -> bool {
        self.0.to_bits() == other.0.to_bits()
    }
}

impl Display for NumberValue {
    /// Whole literals print without `.0`; `-0.0` keeps its sign to stay distinct from `0`.
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if self.0 == 0.0 && self.0.is_sign_negative() {
            return f.write_str("-0.0");
        }
        if is_whole(self.0) && self.0.abs() < 1e15 {
            return write!(f, "{}", self.0 as i64);
        }
        write!(f, "{:?}", self.0)
    }
}

impl LiteralKind for Number {
    type Value = NumberValue;
    const TYPE_NAME: &'static str = "Num";

    fn holds_subtype(level: u32, other: &Term) -> bool {
        other
            .get::<IntType>()
            .is_some_and(|(int, ())| int.level == level)
    }
}

/// The subtype `Int` at a level: holds every whole `Number` literal on that level, and is itself
/// held by `Num` on that level.
#[derive(PartialEq, Clone, Debug)]
pub struct IntType {
    pub level: u32,
}

impl Symbol for IntType {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("Int")?;
        if self.level != INT_PLAIN_LEVEL {
            write!(f, "@{}", self.level)?;
        }
        Ok(())
    }

    fn lift(&self, _: &()) -> Option<Term> {
        Some(int_type(self.level + 1))
    }

    fn lower(&self, _: &()) -> Option<Term> {
        Some(int_type(self.level.checked_sub(1)?))
    }

    fn on_level(&self, _: &(), level: u32) -> bool {
        self.level == level
    }

    fn levels(&self, _: &(), into: &mut BTreeSet<u32>) {
        into.insert(self.level);
    }

    fn as_input(&self, _: &()) -> AsInput {
        AsInput::Base
    }

    fn holds(&self, _: &(), other: &Term) -> bool {
        other
            .get::<Literal<Number>>()
            .is_some_and(|(lit, ())| lit.level == self.level && is_whole(lit.value.0))
    }
}

/// The number literal `value` on level `level`.
pub fn number(value: f64, level: u32) -> Term {
    literal::<Number>(NumberValue(value), level)
}

/// `Num` holding the number literals on level `level`.
pub fn num_type(level: u32) -> Term {
    base_type::<Number>(level)
}

/// `Int` holding the whole number literals on level `level`.
pub fn int_type(level: u32) -> Term {
    Term::new(IntType { level }, ())
}
