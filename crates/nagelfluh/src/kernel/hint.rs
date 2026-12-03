//! What a node was written as, for display and error messages. Not part of its meaning.

use std::{ops::Range, sync::Arc};

/// A name and a place in the source. Equality ignores it: two nodes that differ only in their
/// hints are the same term.
#[derive(Clone, Debug, Default)]
pub struct Hint {
    pub name: Option<Arc<str>>,
    /// Byte range in the source text.
    pub span: Option<Range<usize>>,
}

impl PartialEq for Hint {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Hint {
    pub fn new(name: &str, span: Range<usize>) -> Self {
        Hint {
            name: Some(name.into()),
            span: Some(span),
        }
    }
}
