//! Leaves: the atoms that hold nothing. A leaf is a name on a level. Knows nothing of boxes or
//! of sets of leaves.

use std::sync::Arc;

/// The level a leaf is on: 0 for values, 1 for their types, and so on in both directions.
pub type Level = i64;

/// What a leaf says, apart from its level: a name.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Token {
    Name(Arc<str>),
}

impl Token {
    pub fn name(name: &str) -> Self {
        Token::Name(name.into())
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
