//! CPU evaluation of a residual program for values of its inputs: the frame stage at run time,
//! every stage in tests. Nodes outside loops are computed once, in order; a loop runs its body's
//! nodes as often as its count says. Knows the residual program, not WGSL.

use crate::residual::{NodeId, Op, Program, Stage};

/// The value of an input's component, by the source's name and the component.
pub type Givens<'a> = &'a dyn Fn(&str, usize) -> f32;

/// The value of every node computed, one entry per component; empty for nodes not computed.
pub type Values = Vec<Vec<f32>>;

/// Computes every node outside loop bodies up to stage `last`, in order, and the bodies as
/// often as their loops run.
pub fn evaluate(program: &Program, givens: Givens, last: Stage) -> Values {
    let scopes = program.scopes();
    let mut evaluation = Evaluation {
        program,
        givens,
        scopes: &scopes,
        values: vec![Vec::new(); program.nodes.len()],
    };
    for (id, node) in program.nodes.iter().enumerate() {
        if scopes[id].is_none() && node.stage <= last {
            evaluation.node(id);
        }
    }
    evaluation.values
}

/// The value of the result, all stages computed.
pub fn result(program: &Program, givens: Givens) -> Vec<f32> {
    evaluate(program, givens, Stage::Pixel).swap_remove(program.result)
}

struct Evaluation<'p, 'g> {
    program: &'p Program,
    givens: Givens<'g>,
    scopes: &'p [Option<usize>],
    values: Values,
}

impl Evaluation<'_, '_> {
    fn node(&mut self, id: NodeId) {
        let node = &self.program.nodes[id];
        let value = match &node.op {
            Op::Constant(x) => vec![*x],
            Op::Input(input) => vec![(self.givens)(&input.name, input.component)],
            // The arguments fit: lowering asked the primitive for their widths. A primitive that
            // fails on numbers it takes gives no value.
            Op::Primitive(primitive) => {
                let arguments: Vec<Vec<f64>> = node
                    .children
                    .iter()
                    .map(|&c| self.values[c].iter().map(|&x| f64::from(x)).collect())
                    .collect();
                let computed = primitive.compute(&arguments).unwrap_or_default();
                computed.into_iter().map(|x| x as f32).collect()
            }
            Op::Tuple => node
                .children
                .iter()
                .flat_map(|&c| self.values[c].iter().copied())
                .collect(),
            Op::Component(i) => vec![self.values[node.children[0]][*i]],
            Op::Iterate(loop_index) => self.run_loop(*loop_index, id),
            // Set by the loop before each pass over its body.
            Op::LoopState { .. } => self.values[id].clone(),
        };
        self.values[id] = value;
    }

    /// Runs the body `count` times from the initial state; the value is the final state. A
    /// count that is not a whole number of at least 0 is an error, as in the kernel: every
    /// number of the state is then NaN, the run-time `!`.
    fn run_loop(&mut self, loop_index: usize, id: NodeId) -> Vec<f32> {
        let children = &self.program.nodes[id].children;
        let count = self.values[children[0]][0];
        if !(count >= 0.0 && count.fract() == 0.0) {
            return vec![f32::NAN; children.len() - 1];
        }
        let count = count as usize;
        let mut state: Vec<f32> = children[1..].iter().map(|&c| self.values[c][0]).collect();
        let body: Vec<NodeId> = (0..self.program.nodes.len())
            .filter(|&n| self.scopes[n] == Some(loop_index))
            .filter(|&n| !matches!(self.program.nodes[n].op, Op::LoopState { .. }))
            .collect();
        let the_loop = &self.program.loops[loop_index];
        for _ in 0..count {
            for (&node, &x) in the_loop.state.iter().zip(&state) {
                self.values[node] = vec![x];
            }
            for &n in &body {
                self.node(n);
            }
            state = the_loop.next.iter().map(|&n| self.values[n][0]).collect();
        }
        state
    }
}
