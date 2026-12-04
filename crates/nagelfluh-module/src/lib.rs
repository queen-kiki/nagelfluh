//! What a library needs to offer itself as a module of nagelfluh: a module is a named bundle of
//! declarations, as plain data, with the functions that realise them in each stage. No parser,
//! no checker, no evaluator, no domain: a library depends on this crate and nothing of the
//! language.

mod declaration;
mod editor;
mod handle;
mod module;
mod ty;
mod value;

pub use declaration::{
    Compute, Constant, Declaration, Given, GivenStage, ImagePass, Kind, Parameter, Realisations,
    TrackComputation, TypeFormer, Typing, TypingError, Wgsl,
};
pub use editor::{ColourRole, Control};
pub use handle::{Handle, HandleError};
pub use module::{LoadError, Loaded, Module, load};
pub use ty::{Field, Type, Width};
pub use value::{RealisationError, Value};
