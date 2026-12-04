//! The values a realisation receives and returns: numbers, and handles to values the offering
//! crates understand.

use std::hash::{Hash, Hasher};

use crate::handle::Handle;

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    /// So many numbers.
    Number(Vec<f64>),
    /// A whole-track value or a GPU value, opaque to the language.
    Handle(Handle),
}

/// A realisation that could not compute its value.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum RealisationError {
    #[error("{declaration}: argument {index} is not a {expected}")]
    Argument {
        declaration: String,
        index: usize,
        expected: String,
    },
    #[error(transparent)]
    Handle(#[from] crate::handle::HandleError),
    #[error("{declaration}: {message}")]
    Failed {
        declaration: String,
        message: String,
    },
}

impl Value {
    pub fn scalar(x: f64) -> Value {
        Value::Number(vec![x])
    }

    /// The numbers of a `Number`.
    pub fn numbers(&self) -> Option<&[f64]> {
        match self {
            Value::Number(values) => Some(values),
            Value::Handle(_) => None,
        }
    }

    /// A hash of the value, for a memo key: numbers by their bits, handles by their identity.
    pub fn identity(&self, state: &mut impl Hasher) {
        match self {
            Value::Number(values) => values.iter().for_each(|x| x.to_bits().hash(state)),
            Value::Handle(handle) => handle.id().hash(state),
        }
    }
}
