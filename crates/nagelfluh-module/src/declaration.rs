//! A declaration: a name, its type, and what it is. Realisations are a closed set, one per
//! stage a value can live in; a declaration states the ones it has.

use std::sync::Arc;

use crate::{
    editor::{ColourRole, Control},
    ty::Type,
    value::{RealisationError, Value},
};

/// A function computing a value from argument values.
pub type Compute = Arc<dyn Fn(&[Value]) -> Result<Value, RealisationError> + Send + Sync>;

/// The width of the result for the widths of the arguments, `None` for widths the constant
/// does not take: for constants that work at every width.
pub type Widths = Arc<dyn Fn(&[usize]) -> Option<usize> + Send + Sync>;

/// A filter over a whole signal: its numbers, the step between samples in seconds, the samples;
/// one value per sample.
pub type FilterRun = Arc<dyn Fn(&[f32], f32, &[f32]) -> Vec<f32> + Send + Sync>;

#[derive(Clone)]
pub struct Declaration {
    pub name: String,
    pub kind: Kind,
    pub tooltip: Option<String>,
    pub colour: ColourRole,
}

#[derive(Clone)]
pub enum Kind {
    /// A base type (`Sound`), named by the declaration; its values are opaque to the language.
    Type,
    Constant(Constant),
    Given(Given),
    /// Written in nagelfluh: a term that may name the declarations before it and the members of
    /// the modules required.
    Definition {
        source: String,
    },
}

/// A parameter of a constant: its name, its type, and the control the editor shows for it.
#[derive(Clone, Debug, PartialEq)]
pub struct Parameter {
    pub name: String,
    pub ty: Type,
    pub control: Control,
}

/// A function or value offered by a module.
#[derive(Clone)]
pub struct Constant {
    pub parameters: Vec<Parameter>,
    /// The result type for the parameters' types.
    pub result: Type,
    /// The result width for other widths, when the parameters' widths are only examples (a
    /// component-wise builtin works at every width).
    pub widths: Option<Widths>,
    /// Acts component by component on numbers: it distributes over tuples, and a `Num 1`
    /// argument is used for every component.
    pub componentwise: bool,
    pub realisations: Realisations,
}

/// The stages a constant can be computed in.
#[derive(Clone, Default)]
pub struct Realisations {
    /// At check time, on constant arguments.
    pub fold: Option<Compute>,
    /// Once per frame, on the CPU.
    pub frame: Option<Compute>,
    /// Per pixel, in WGSL.
    pub pixel: Option<Wgsl>,
    /// Over whole-track values, once per edit.
    pub track: Option<TrackComputation>,
    /// An image-to-image pass of the renderer. Declared only; no stage runs it yet.
    pub image: Option<ImagePass>,
    /// Over a whole signal, a function of time, given as the parameter of function type; the
    /// parameters before it are its numbers, the one after it the time it is read at.
    pub filter: Option<FilterRun>,
    /// The host supplies the value per frame (a feature of a track at a time): the language
    /// never computes it.
    pub supplied: bool,
}

/// A WGSL expression with `{0}`, `{1}`, .. for the arguments, and helper functions emitted once
/// before the scene's function.
#[derive(Clone, Debug, PartialEq)]
pub struct Wgsl {
    pub expression: String,
    pub helper: Option<String>,
}

/// A computation over whole-track values. Its result is remembered by the declaration's name,
/// its arguments and the identities of its inputs (`Value::identity`).
#[derive(Clone)]
pub struct TrackComputation {
    pub compute: Compute,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ImagePass {
    pub name: String,
}

/// A value the host supplies: its type, and the stage it lives in.
#[derive(Clone, Debug, PartialEq)]
pub struct Given {
    pub ty: Type,
    pub stage: GivenStage,
}

/// Where a given's value comes from.
#[derive(Clone, Debug, PartialEq)]
pub enum GivenStage {
    /// Per pixel, a WGSL expression of the scene function's parameters (`p`).
    Pixel { wgsl: String },
    /// Per frame, from the host (`t`).
    Frame,
    /// Once per track, from the host: a whole-track value or a signal.
    Track,
}
