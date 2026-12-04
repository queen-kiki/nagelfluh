//! The residual program: what is left of a term after reduction, as plain data. A first-order
//! DAG of stuck builtin nodes over givens, each node with its type (a number of components)
//! and its stage. Knows the symbols it is lowered from, not how it is evaluated or emitted.

mod error;
mod lower;

use std::{ops::Range, sync::Arc};

use crate::{builtin::Builtin, given::Role};

pub use error::LowerError;
pub use lower::{lower_scene, lower_value};

/// Index of a node in `Program::nodes`.
pub type NodeId = usize;

/// When a node can be computed, by what it depends on. Ordered: a node's stage is the latest
/// of its children's.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Stage {
    /// Depends on nothing: a number, folded by reduction.
    Constant,
    /// Depends on the time at which a signal is tabulated: once per edit, over the whole track.
    Track,
    /// Depends on `t` and the features: once per frame, on the CPU; enters the shader as a
    /// uniform.
    Frame,
    /// Depends on `p`: per pixel and step, in WGSL.
    Pixel,
}

/// What a node computes.
#[derive(Clone, Debug)]
pub enum Op {
    Constant(f32),
    Given(Role),
    Builtin(Arc<Builtin>),
    /// The components of the children, in order.
    Tuple,
    /// One component of the child.
    Component(usize),
    /// The final state of `Program::loops[i]`. Children: the count, then the initial state,
    /// one scalar per component.
    Iterate(usize),
    /// A feature read at the time given by the child.
    Sample(Arc<str>),
    /// `signals[i]` read at the time given by the child.
    Filtered(usize),
    /// `knobs[index]`, its boxed value used when nothing overrides it.
    Knob {
        index: usize,
        value: f32,
    },
    /// The whole-track value `tracks[i]`, a handle. No components; a builtin with a frame
    /// realisation reads it.
    Handle(usize),
}

#[derive(Clone, Debug)]
pub struct Node {
    pub op: Op,
    pub children: Vec<NodeId>,
    /// Number of components: 1 is `f32`, 2 to 4 are `vecN<f32>`.
    pub width: usize,
    pub stage: Stage,
    /// The place in the source this node was written at, as far as it is known.
    pub span: Option<Range<usize>>,
}

/// A loop whose count is not known at reduction. Its state is one scalar given per component;
/// `next` holds the state after one step, one scalar node per component.
#[derive(Clone, Debug, Default)]
pub struct Loop {
    pub state: Vec<NodeId>,
    pub next: Vec<NodeId>,
}

/// Nodes in topological order: every child comes before its parent.
#[derive(Clone, Debug)]
pub struct Program {
    pub nodes: Vec<Node>,
    pub result: NodeId,
    pub loops: Vec<Loop>,
}

/// A filter over a signal, the signal being a program of the signal time and the features.
#[derive(Clone, Debug)]
pub struct Signal {
    /// A module's constant with a `track` realisation.
    pub filter: Arc<Builtin>,
    /// Where among the filter's parameters the signal goes; `parameters` are the others.
    pub signal_at: usize,
    pub parameters: Vec<f32>,
    pub program: Program,
}

/// A whole-track value: a host's track given (`audio`), or a module constant's `track`
/// realisation applied to numbers and earlier whole-track values. Computed once per edit.
#[derive(Clone, Debug)]
pub enum TrackSource {
    Given {
        name: Arc<str>,
        ty: Arc<str>,
    },
    Apply {
        constant: Arc<Builtin>,
        arguments: Vec<TrackArgument>,
        ty: Arc<str>,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum TrackArgument {
    Number(Vec<f32>),
    /// `tracks[i]`, which comes before.
    Track(usize),
}

impl TrackSource {
    /// The name of the base type of the value.
    pub fn ty(&self) -> &str {
        match self {
            TrackSource::Given { ty, .. } | TrackSource::Apply { ty, .. } => ty,
        }
    }
}

/// A knob of a scene: its place, its boxed value, and the control of the parameter it is
/// plugged into with the marker's overrides over it.
#[derive(Clone, Debug)]
pub struct KnobEntry {
    pub span: Option<Range<usize>>,
    pub value: f32,
    pub whole: bool,
    pub control: nagelfluh_module::Control,
    /// The marker's overrides, kept to merge with the parameter's control once it is known.
    pub overrides: nagelfluh_module::Control,
}

/// A scene: the program of the distance, the signals it reads and the whole-track values. A
/// signal's program reads only signals before it; a track value only track values before it.
#[derive(Clone, Debug)]
pub struct Residual {
    pub program: Program,
    pub signals: Vec<Signal>,
    pub tracks: Vec<TrackSource>,
    /// The knobs, in the order lowering met them.
    pub knobs: Vec<KnobEntry>,
}

impl Node {
    /// The WGSL type, for one to four components.
    pub fn wgsl_type(&self) -> Option<&'static str> {
        wgsl_type(self.width)
    }
}

pub fn wgsl_type(width: usize) -> Option<&'static str> {
    ["f32", "vec2<f32>", "vec3<f32>", "vec4<f32>"]
        .get(width.wrapping_sub(1))
        .copied()
}

impl Program {
    /// For each node, the loop whose body it belongs to: the innermost loop whose state it
    /// depends on. A loop lowered inside another's body has the larger index.
    pub fn scopes(&self) -> Vec<Option<usize>> {
        let mut scopes: Vec<Option<usize>> = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let own = match node.op {
                Op::Given(Role::LoopState { loop_index, .. }) => Some(loop_index),
                _ => None,
            };
            let inherited = node.children.iter().filter_map(|&c| scopes[c]).max();
            scopes.push(own.max(inherited));
        }
        scopes
    }

    /// Number of nodes per stage, in the order of `Stage`.
    pub fn census(&self) -> [usize; 4] {
        let mut counts = [0; 4];
        for node in &self.nodes {
            counts[node.stage as usize] += 1;
        }
        counts
    }
}
