//! The values a realisation receives and returns: numbers, natural numbers, booleans, records,
//! and handles to values the offering crates understand.

use std::hash::{Hash, Hasher};

use crate::handle::Handle;

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    /// `Num n`: n floats.
    Number(Vec<f32>),
    Nat(u64),
    Bool(bool),
    /// Atoms in order, each with its label if it has one; a bare box has none.
    Record(Vec<(Option<String>, Value)>),
    /// A signal (a function of time) sampled over the whole track every `step_seconds`, from 0.
    Signal {
        step_seconds: f32,
        values: Vec<f32>,
    },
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
    pub fn scalar(x: f32) -> Value {
        Value::Number(vec![x])
    }

    /// The floats of a `Num n`.
    pub fn numbers(&self) -> Option<&[f32]> {
        match self {
            Value::Number(values) => Some(values),
            _ => None,
        }
    }

    /// A hash of the value, for a memo key: numbers by their bits, handles by their identity.
    pub fn identity(&self, state: &mut impl Hasher) {
        match self {
            Value::Number(values) => values.iter().for_each(|x| x.to_bits().hash(state)),
            Value::Nat(n) => n.hash(state),
            Value::Bool(b) => b.hash(state),
            Value::Record(atoms) => atoms.iter().for_each(|(label, value)| {
                label.hash(state);
                value.identity(state);
            }),
            Value::Signal {
                step_seconds,
                values,
            } => {
                step_seconds.to_bits().hash(state);
                values.iter().for_each(|x| x.to_bits().hash(state));
            }
            Value::Handle(handle) => handle.id().hash(state),
        }
    }
}
