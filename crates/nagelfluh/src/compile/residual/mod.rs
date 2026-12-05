//! The residual program: what is left of a value after evaluation on unknowns, as plain data. A
//! first-order DAG of primitive nodes over inputs and constants, each node with its width (a
//! number of components) and its stage, and loops whose bodies are nodes of the same DAG. Also
//! the signals a scene filters, each a program of the signal time, the knobs it reads, and the
//! whole-track values it reads, each a description of how to compute it. Knows the seam it is
//! lowered from, not how it is evaluated or emitted.

mod error;
mod lower;

use std::{collections::BTreeSet, ops::Range, sync::Arc};

use nagelfluh_module::Control;

use crate::kernel::{Filter, Primitive};

pub use error::LowerError;
pub use lower::{Bound, Lowered, lower};

/// Index of a node in `Program::nodes`.
pub type NodeId = usize;

/// When a node can be computed, by what it depends on. Ordered: a node's stage is the latest
/// of its children's.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Stage {
    /// Depends on nothing: a number, folded by evaluation.
    Constant,
    /// Depends on inputs known once per edit; enters the shader as a uniform.
    Track,
    /// Depends on inputs known once per frame, on the CPU; enters the shader as a uniform.
    Frame,
    /// Depends on inputs known per pixel: in WGSL.
    Pixel,
}

/// One component of an input, as the caller described where its numbers come from.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Input {
    /// The label of the input in the program.
    pub label: Arc<str>,
    /// The caller's name of the source: a parameter of the WGSL function for a pixel input, the
    /// key the host's values are read by otherwise.
    pub name: Arc<str>,
    pub component: usize,
    pub width: usize,
}

/// What a node computes.
#[derive(Clone, Debug)]
pub enum Op {
    Constant(f32),
    Input(Input),
    Primitive(Arc<dyn Primitive>),
    /// The components of the children, in order.
    Tuple,
    /// One component of the child.
    Component(usize),
    /// The final state of `Program::loops[i]`, one component per number. Children: the count,
    /// then the initial state, one scalar each.
    Iterate(usize),
    /// Number `component` of the state of `Program::loops[loop_index]` as its body sees it, set
    /// before each pass over the body.
    LoopState {
        loop_index: usize,
        component: usize,
    },
    /// The feature of the track named so, read at the time given by the child: supplied by the
    /// host per frame.
    Feature(Arc<str>),
    /// `Residual::signals[i]` read at the time given by the child, from its table.
    Filtered(usize),
    /// `Residual::knobs[index]`; its written value when nothing overrides it.
    Knob {
        index: usize,
        value: f32,
    },
    /// The time a signal is tabulated at, in a signal's program.
    SignalTime,
    /// The whole-track value `Residual::handles[i]`: one atom and no number, read by a
    /// primitive's CPU realisation.
    Handle(usize),
    /// `Program::functions[i]`, a function a primitive is given: one atom and no number.
    Function(usize),
}

/// How to compute a whole-track value, once per edit, by the host.
#[derive(Clone, Debug)]
pub enum TrackSource {
    /// The value the host binds to an input, by the source's name.
    Input(Input),
    /// A module constant's `track` realisation on numbers and earlier whole-track values.
    Apply {
        primitive: Arc<dyn Primitive>,
        arguments: Vec<TrackArgument>,
    },
}

/// An argument of a whole-track computation.
#[derive(Clone, Debug, PartialEq)]
pub enum TrackArgument {
    Numbers(Vec<f32>),
    /// `Residual::handles[i]`, which comes before.
    Handle(usize),
}

/// A parameter of a filter: a number, or a knob read at its value when tabulating.
#[derive(Clone, Debug, PartialEq)]
pub enum SignalParameter {
    Number(f32),
    Knob { index: usize, value: f32 },
}

/// A filter over a signal, the signal a program of `Op::SignalTime` and the features; it reads
/// only signals before it.
#[derive(Clone, Debug)]
pub struct Signal {
    pub filter: Arc<dyn Filter>,
    pub parameters: Vec<SignalParameter>,
    pub program: Program,
    /// The knobs its parameters and its program read: turning one means tabulating again.
    pub knobs: Vec<usize>,
}

/// A knob of a scene: where it is written, its written value and its control's settings.
#[derive(Clone, Debug)]
pub struct KnobEntry {
    pub span: Range<usize>,
    pub value: f32,
    pub control: Control,
}

/// A loop whose count is not known at evaluation: its state nodes and the state after one pass
/// over its body, one scalar node per number.
#[derive(Clone, Debug, Default)]
pub struct Loop {
    pub state: Vec<NodeId>,
    pub next: Vec<NodeId>,
}

/// Scalar representation of a residual node in WGSL.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum Scalar {
    #[default]
    Float,
    Int,
}

#[derive(Clone, Debug)]
pub struct Node {
    pub op: Op,
    pub children: Vec<NodeId>,
    /// Number of components: 1 is `f32`/`i32`, 2 to 4 are `vecN<f32>`/`vecN<i32>`.
    pub width: usize,
    pub stage: Stage,
    pub scalar: Scalar,
}

/// A function a primitive is given: its result, a node of the pixel stage, and the pixel inputs
/// it is a function of, which no other node of the program reads.
#[derive(Clone, Debug, PartialEq)]
pub struct Function {
    pub result: NodeId,
    pub parameters: Vec<Parameter>,
}

/// Nodes in topological order: every child comes before its parent.
#[derive(Clone, Debug)]
pub struct Program {
    pub nodes: Vec<Node>,
    pub result: NodeId,
    pub loops: Vec<Loop>,
    pub functions: Vec<Function>,
}

/// A parameter of the pixel stage's function: a pixel input's source, by name and width.
#[derive(Clone, Debug, PartialEq)]
pub struct Parameter {
    pub name: String,
    pub width: usize,
}

/// A scene: the program of the distance and the parameters of its pixel stage.
#[derive(Clone, Debug)]
pub struct Residual {
    pub program: Program,
    pub parameters: Vec<Parameter>,
    /// The signals it filters, in order of tabulation.
    pub signals: Vec<Signal>,
    /// The knobs, in the order lowering met them.
    pub knobs: Vec<KnobEntry>,
    /// The whole-track values it reads; each reads only those before it.
    pub handles: Vec<TrackSource>,
    /// The definition of the program each node's value is bound to, for the nodes that are one;
    /// the first written when several are.
    pub names: Vec<(NodeId, Arc<str>)>,
}

impl Op {
    /// Whether a node of this op is one atom and no number: a whole-track value, a function,
    /// or a primitive's result of a base type.
    pub fn holds_no_number(&self) -> bool {
        match self {
            Op::Handle(_) | Op::Function(_) => true,
            Op::Primitive(primitive) => primitive.result_type().is_some(),
            _ => false,
        }
    }
}

impl Node {
    /// The WGSL type, for one to four components.
    pub fn wgsl_type(&self) -> Option<&'static str> {
        match self.scalar {
            Scalar::Float => wgsl_type(self.width),
            Scalar::Int => wgsl_int_type(self.width),
        }
    }
}

pub fn wgsl_type(width: usize) -> Option<&'static str> {
    ["f32", "vec2<f32>", "vec3<f32>", "vec4<f32>"]
        .get(width.wrapping_sub(1))
        .copied()
}

pub fn wgsl_int_type(width: usize) -> Option<&'static str> {
    ["i32", "vec2<i32>", "vec3<i32>", "vec4<i32>"]
        .get(width.wrapping_sub(1))
        .copied()
}

impl Program {
    /// For each node, the loop whose body it belongs to: the innermost loop whose state it
    /// depends on. A loop lowered inside another's body has the larger index; a loop's own node
    /// depends on what its count, its initial state and its body depend on, but its own state.
    pub fn scopes(&self) -> Vec<Option<usize>> {
        let mut depends: Vec<BTreeSet<usize>> = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let mut on: BTreeSet<usize> = node
                .children
                .iter()
                .flat_map(|&c| depends[c].iter().copied())
                .collect();
            match node.op {
                Op::LoopState { loop_index, .. } => {
                    on.insert(loop_index);
                }
                Op::Iterate(loop_index) => {
                    let next = &self.loops[loop_index].next;
                    on.extend(next.iter().flat_map(|&n| depends[n].iter().copied()));
                    on.remove(&loop_index);
                }
                _ => {}
            }
            depends.push(on);
        }
        depends.iter().map(|on| on.last().copied()).collect()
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
