//! Number literals and their base type `Num`. Knows no arithmetic.

use std::fmt::{self, Display, Formatter};

use super::{
    literal::{LiteralKind, base_type, literal},
    term::Term,
};

#[derive(PartialEq, Clone, Debug)]
pub struct Number;

/// A number as written. Two numbers are the same literal when their bit patterns are equal:
/// `0.0` and `-0.0` differ, a NaN equals itself.
#[derive(Clone, Copy, Debug)]
pub struct NumberValue(pub f64);

impl PartialEq for NumberValue {
    fn eq(&self, other: &Self) -> bool {
        self.0.to_bits() == other.0.to_bits()
    }
}

impl Display for NumberValue {
    /// Always with a point, `1.0`, so a number does not read as a name.
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.0)
    }
}

impl LiteralKind for Number {
    type Value = NumberValue;
    const TYPE_NAME: &'static str = "Num";
}

/// The number literal `value` on level `level`.
pub fn number(value: f64, level: u32) -> Term {
    literal::<Number>(NumberValue(value), level)
}

/// `Num` holding the number literals on level `level`.
pub fn num_type(level: u32) -> Term {
    base_type::<Number>(level)
}
