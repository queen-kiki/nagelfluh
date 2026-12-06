//! Leaves: the atoms that hold nothing. A leaf is a name, a number or a text, on a level.
//! Knows nothing of boxes or of sets of leaves.

use std::sync::Arc;

/// The level a leaf is on: 0 for values, 1 for their types, and so on in both directions.
pub type Level = i64;

/// What a leaf says, apart from its level.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Token {
    Name(Arc<str>),
    /// A number, by the bits of its `f64`.
    Number(u64),
    Text(Arc<str>),
}

/// The kinds of leaf a base type holds. `Whole` and `Fraction` together are the numbers.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Kind {
    Name,
    Whole,
    Fraction,
    Text,
}

impl Kind {
    /// Every kind, in the order sets of leaves keep them.
    pub const ALL: [Kind; 4] = [Kind::Name, Kind::Whole, Kind::Fraction, Kind::Text];

    /// The place of this kind in `ALL`.
    pub fn index(self) -> usize {
        match self {
            Kind::Name => 0,
            Kind::Whole => 1,
            Kind::Fraction => 2,
            Kind::Text => 3,
        }
    }
}

impl Token {
    pub fn name(name: &str) -> Self {
        Token::Name(name.into())
    }

    pub fn number(value: f64) -> Self {
        Token::Number(value.to_bits())
    }

    pub fn text(text: &str) -> Self {
        Token::Text(text.into())
    }

    pub fn kind(&self) -> Kind {
        match self {
            Token::Name(_) => Kind::Name,
            Token::Text(_) => Kind::Text,
            Token::Number(bits) => {
                let value = f64::from_bits(*bits);
                if value.is_finite() && value.fract() == 0.0 {
                    Kind::Whole
                } else {
                    Kind::Fraction
                }
            }
        }
    }
}

/// One leaf.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Leaf {
    pub token: Token,
    pub level: Level,
}

impl Leaf {
    pub fn new(token: Token, level: Level) -> Self {
        Leaf { token, level }
    }
}
