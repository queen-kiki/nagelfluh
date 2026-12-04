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
    Compute, Constant, Declaration, FilterRun, Given, GivenStage, Kind, Parameter, Realisations,
    TrackComputation, Wgsl, Widths,
};
pub use editor::{ColourRole, Control};
pub use handle::{Handle, HandleError};
pub use module::Module;
pub use ty::Type;
pub use value::{Function, Member, RealisationError, Value};
