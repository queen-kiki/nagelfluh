//! Text literals and their base type `Text`.

use std::{
    fmt::{self, Display, Formatter},
    sync::Arc,
};

use crate::kernel::{
    literal::{LiteralKind, base_type, literal},
    term::Term,
};

#[derive(PartialEq, Clone, Debug)]
pub struct Text;

/// A text as written; equal when the characters are.
#[derive(PartialEq, Clone, Debug)]
pub struct TextValue(pub Arc<str>);

impl Display for TextValue {
    /// Quoted, with escapes.
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.0)
    }
}

impl LiteralKind for Text {
    type Value = TextValue;
    const TYPE_NAME: &'static str = "Text";
}

/// The text literal `value` on level `level`.
pub fn text(value: &str, level: u32) -> Term {
    literal::<Text>(TextValue(value.into()), level)
}

/// `Text` holding the text literals on level `level`.
pub fn text_type(level: u32) -> Term {
    base_type::<Text>(level)
}
