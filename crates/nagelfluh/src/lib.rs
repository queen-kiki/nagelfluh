//! nagelfluh: a small language whose terms denote sets of flat tuples of atoms.

pub mod builtin;
pub mod compile;
pub mod edit;
pub mod editor;
pub mod host;
pub mod kernel;
pub mod language;
pub mod modules;
pub mod parse;

pub use compile::{eval, residual, scene, value, wgsl};
pub use edit::blank;
pub use editor::{canvas_style, type_names};

use compile::handles;
