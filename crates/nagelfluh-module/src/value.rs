//! The values a realisation receives and returns: numbers, handles to values the offering
//! crates understand, and functions of the program as shader text.

use std::{
    hash::{Hash, Hasher},
    sync::Arc,
};

use crate::handle::Handle;

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    /// So many numbers.
    Number(Vec<f64>),
    /// A whole-track value or a GPU value, opaque to the language.
    Handle(Handle),
    /// A function of the program a constant was given.
    Function(Function),
}

/// A function of the program as a realisation receives it: WGSL, and what the function reads
/// this frame. The text changes once per edit, the uniforms once per frame.
#[derive(Clone, Debug, PartialEq)]
pub struct Function {
    /// The declaration of the uniform struct, then the function.
    pub wgsl: Arc<str>,
    /// The function's name in `wgsl`. It takes its one parameter, a vector as wide as the
    /// function takes numbers (`f32` for one), and the uniform struct.
    pub name: Arc<str>,
    /// The uniform struct's name in `wgsl`.
    pub uniform_struct: Arc<str>,
    /// The struct's members in order; a struct without any has one unused `f32`.
    pub members: Arc<[Member]>,
    /// The uniform buffer for this frame, in 32-bit words, laid out as the struct.
    pub uniforms: Vec<f32>,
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

/// A member of a function's uniform struct: `f32` for one component, `vecN<f32>` for more, and
/// where its first component is in the uniform buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Member {
    pub components: usize,
    pub first_word: usize,
}

impl Value {
    pub fn scalar(x: f64) -> Value {
        Value::Number(vec![x])
    }

    /// The numbers of a `Number`.
    pub fn numbers(&self) -> Option<&[f64]> {
        match self {
            Value::Number(values) => Some(values),
            Value::Handle(_) | Value::Function(_) => None,
        }
    }

    /// A hash of the value, for a memo key: numbers by their bits, handles by their identity,
    /// a function by its text and its uniforms.
    pub fn identity(&self, state: &mut impl Hasher) {
        match self {
            Value::Number(values) => values.iter().for_each(|x| x.to_bits().hash(state)),
            Value::Handle(handle) => handle.id().hash(state),
            Value::Function(function) => {
                function.wgsl.hash(state);
                function
                    .uniforms
                    .iter()
                    .for_each(|x| x.to_bits().hash(state));
            }
        }
    }
}
