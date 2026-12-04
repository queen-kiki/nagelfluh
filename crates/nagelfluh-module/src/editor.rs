//! What the node editor needs and the calculus does not. Plain data; the kernel ignores it.

use crate::value::Value;

/// An inline control for a parameter, or a field of a record parameter.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Control {
    /// Shown instead of the parameter's name.
    pub label: Option<String>,
    pub minimum: Option<f32>,
    pub maximum: Option<f32>,
    pub step: Option<f32>,
    /// As text: `s`, `Hz`, `dB`.
    pub unit: Option<String>,
    pub default: Option<Value>,
    /// The options of a choice, in order.
    pub options: Vec<String>,
    pub tooltip: Option<String>,
}

/// The colour role of what a declaration produces, for wires and sockets.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ColourRole {
    #[default]
    Number,
    Vector,
    Signal,
    Track,
    Field,
    Image,
    Shape,
}
