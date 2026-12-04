//! CPU evaluation of a residual program for values of its inputs: the frame stage at run time,
//! every stage in tests. Knows the residual program, not WGSL.

use crate::residual::{NodeId, Op, Program, Stage};

/// The value of an input's component, by the source's name and the component.
pub type Givens<'a> = &'a dyn Fn(&str, usize) -> f32;

/// The value of every node computed, one entry per component; empty for nodes not computed.
pub type Values = Vec<Vec<f32>>;

/// Computes every node up to stage `last`, in order.
pub fn evaluate(program: &Program, givens: Givens, last: Stage) -> Values {
    let mut values: Values = vec![Vec::new(); program.nodes.len()];
    for (id, node) in program.nodes.iter().enumerate() {
        if node.stage <= last {
            values[id] = node_value(program, &values, givens, id);
        }
    }
    values
}

/// The value of the result, all stages computed.
pub fn result(program: &Program, givens: Givens) -> Vec<f32> {
    evaluate(program, givens, Stage::Pixel).swap_remove(program.result)
}

fn node_value(program: &Program, values: &Values, givens: Givens, id: NodeId) -> Vec<f32> {
    let node = &program.nodes[id];
    match &node.op {
        Op::Constant(x) => vec![*x],
        Op::Input(input) => vec![givens(&input.name, input.component)],
        // The arguments fit: lowering asked the primitive for their widths. A primitive that
        // fails on numbers it takes gives no value.
        Op::Primitive(primitive) => {
            let arguments: Vec<Vec<f64>> = node
                .children
                .iter()
                .map(|&c| values[c].iter().map(|&x| f64::from(x)).collect())
                .collect();
            let computed = primitive.compute(&arguments).unwrap_or_default();
            computed.into_iter().map(|x| x as f32).collect()
        }
        Op::Tuple => node
            .children
            .iter()
            .flat_map(|&c| values[c].iter().copied())
            .collect(),
        Op::Component(i) => vec![values[node.children[0]][*i]],
    }
}
