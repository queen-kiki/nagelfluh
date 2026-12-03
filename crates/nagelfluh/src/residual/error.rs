//! What cannot be lowered, and where it was written.

use std::ops::Range;

/// An error of lowering. Each names the node it belongs to and the byte range in the source the
/// node was written at, when known.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum LowerError {
    #[error("function {name} where a value is needed")]
    Function {
        name: String,
        span: Option<Range<usize>>,
    },
    #[error("{head} is applied but is not a function")]
    NotAFunction {
        head: String,
        span: Option<Range<usize>>,
    },
    #[error("{builtin} does not take arguments of sizes {widths:?}")]
    Mismatch {
        builtin: &'static str,
        widths: Vec<usize>,
        span: Option<Range<usize>>,
    },
    #[error("index {index} outside a value of size {width}")]
    Index {
        index: String,
        width: usize,
        span: Option<Range<usize>>,
    },
    #[error("{term} is not a value of a scene")]
    NotAValue {
        term: String,
        span: Option<Range<usize>>,
    },
    #[error("{name} cannot be used here")]
    Given {
        name: String,
        span: Option<Range<usize>>,
    },
    #[error("{filter} parameter {parameter} is not a number: {term}")]
    Parameter {
        filter: &'static str,
        parameter: &'static str,
        term: String,
        span: Option<Range<usize>>,
    },
    #[error("{what} read at a time that depends on p")]
    TimeOfPosition {
        what: String,
        span: Option<Range<usize>>,
    },
    #[error("loop state of size {from} becomes size {to}")]
    LoopWidth {
        from: usize,
        to: usize,
        span: Option<Range<usize>>,
    },
    #[error("result of size {width}, a distance has size 1")]
    NotADistance {
        width: usize,
        span: Option<Range<usize>>,
    },
}

impl LowerError {
    /// The byte range in the source the error belongs to.
    pub fn span(&self) -> Option<Range<usize>> {
        match self {
            LowerError::Function { span, .. }
            | LowerError::NotAFunction { span, .. }
            | LowerError::Mismatch { span, .. }
            | LowerError::Index { span, .. }
            | LowerError::NotAValue { span, .. }
            | LowerError::Given { span, .. }
            | LowerError::Parameter { span, .. }
            | LowerError::TimeOfPosition { span, .. }
            | LowerError::LoopWidth { span, .. }
            | LowerError::NotADistance { span, .. } => span.clone(),
        }
    }
}
