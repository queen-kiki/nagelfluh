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

/// A typing rule that computes the result type from the argument types, for declarations that
/// work at every width.
pub type Typing = Arc<dyn Fn(&[Type]) -> Result<Type, TypingError> + Send + Sync>;

/// Arguments a typing rule does not accept: what it expected, and the types it was given.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
#[error("{expected}")]
pub struct TypingError {
    pub expected: String,
}

#[derive(Clone)]
pub struct Declaration {
    pub name: String,
    pub kind: Kind,
    pub tooltip: Option<String>,
    pub colour: ColourRole,
}

#[derive(Clone)]
pub enum Kind {
    TypeFormer(TypeFormer),
    Constant(Constant),
    Given(Given),
    /// Written in nagelfluh, checked against the declarations before it.
    Definition {
        source: String,
    },
}

/// A base type: its name is the declaration's, `widths` the number of `Nat` arguments it takes
/// (`Curve n` takes one).
#[derive(Clone, Debug, PartialEq)]
pub struct TypeFormer {
    pub widths: usize,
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
    /// The result type for the parameters' types, or a computed rule when the parameters'
    /// types are only examples (a component-wise builtin works at every width).
    pub result: Type,
    pub typing: Option<Typing>,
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

impl Declaration {
    /// The base type names this declaration's types mention.
    pub fn named_types(&self) -> Vec<String> {
        let mut names = Vec::new();
        match &self.kind {
            Kind::Constant(constant) => {
                constant
                    .parameters
                    .iter()
                    .for_each(|p| p.ty.named_types(&mut names));
                constant.result.named_types(&mut names);
            }
            Kind::Given(given) => given.ty.named_types(&mut names),
            Kind::TypeFormer(_) | Kind::Definition { .. } => {}
        }
        names
    }
}
