//! What cannot be lowered. Values carry no places, so the errors say what was found.

/// An error of lowering: a part of the value the residual program cannot express.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum LowerError {
    #[error("function {found} where a number is needed")]
    Function { found: String },
    #[error("several alternatives where a number is needed: {found}")]
    Sum { found: String },
    #[error("{found} is not a number")]
    NotANumber { found: String },
    #[error("input ?{identity} has no source")]
    Unbound { identity: u64 },
    #[error("{primitive} does not take arguments of sizes {widths:?}")]
    Mismatch {
        primitive: String,
        widths: Vec<usize>,
    },
}
