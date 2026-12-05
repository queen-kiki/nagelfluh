//! A declaration: a name, its type, and what it is. Realisations are a closed set, one per
//! stage a value can live in; a declaration states the ones it has.

use std::sync::Arc;

use crate::{
    editor::Control,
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
}

#[derive(Clone)]
pub enum Kind {
    /// A base type (`Sound`), named by the declaration; its values are opaque to the language.
    Type,
    Constant(Constant),
    /// A constant that takes its parameters as one record, each under its name, in place of
    /// one after the other: `f (a: 1.0, b: 2.0)`. A record with some of the labels dissolves
    /// into it (`f (a: 1.0, rest)`).
    Uncurried(Constant),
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
    /// Once per frame: numbers on the CPU, or one value of a base type (a picture, say), which
    /// its realisation may make on the GPU.
    pub frame: Option<Compute>,
    /// Per pixel, in WGSL.
    pub pixel: Option<Wgsl>,
    /// Per pixel, in WGSL, when arguments and result are `i32`.
    pub pixel_int: Option<Wgsl>,
    /// Whether `Int` arguments give an `Int` result (e.g. `+`, `*`, `-`, `min`, `max`, `mod`).
    pub preserves_int: bool,
    /// Whether the result is always `Int` (e.g. `count`).
    pub returns_int: bool,
    /// Whether this constant is a native-side intrinsic hidden from editor add menus.
    pub intrinsic: bool,
    /// Over whole-track values, once per edit.
    pub track: Option<TrackComputation>,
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
