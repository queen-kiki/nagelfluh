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
    #[error("{what} read at a time that depends on a pixel input")]
    TimeOfPixel { what: String },
    #[error("signal reads input ?{identity}")]
    SignalReadsInput { identity: u64 },
    #[error("knob setting {name} unknown or of the wrong kind")]
    KnobSetting { name: String },
    #[error("{found} is not known once per edit")]
    NotPerEdit { found: String },
    #[error("whole-track value {found} where a number is needed")]
    Handle { found: String },
    #[error("{primitive} does not take arguments of sizes {widths:?}")]
    Mismatch {
        primitive: String,
        widths: Vec<usize>,
    },
}
