//! The residual program: what is left of a value after evaluation on unknowns, as plain data. A
//! first-order DAG of primitive nodes over inputs and constants, each node with its width (a
//! number of components) and its stage, and loops whose bodies are nodes of the same DAG. Knows the seam it is lowered from, not how it is
//! evaluated or emitted.

mod error;
mod lower;

use std::{collections::BTreeSet, sync::Arc};

use crate::kernel::Primitive;

pub use error::LowerError;
pub use lower::{Bound, lower};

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
}

/// A loop whose count is not known at evaluation: its state nodes and the state after one pass
/// over its body, one scalar node per number.
#[derive(Clone, Debug, Default)]
pub struct Loop {
    pub state: Vec<NodeId>,
    pub next: Vec<NodeId>,
}

#[derive(Clone, Debug)]
pub struct Node {
    pub op: Op,
    pub children: Vec<NodeId>,
    /// Number of components: 1 is `f32`, 2 to 4 are `vecN<f32>`.
    pub width: usize,
    pub stage: Stage,
}

/// Nodes in topological order: every child comes before its parent.
#[derive(Clone, Debug)]
pub struct Program {
    pub nodes: Vec<Node>,
    pub result: NodeId,
    pub loops: Vec<Loop>,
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
