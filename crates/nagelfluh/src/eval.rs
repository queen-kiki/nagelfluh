//! CPU evaluation of a residual program for an assignment of the givens: the frame stage at
//! run time, every stage in tests. Also the tabulation of signals over a track.
//! Knows the residual program, not WGSL.

use nagelfluh_module::Value;

use crate::{
    given::Role,
    residual::{NodeId, Op, Program, Residual, Stage},
};

/// Signals are tabulated at this rate, in samples per second, and read with linear
/// interpolation; four samples per frame at 60 frames per second.
pub const TABLE_RATE: f32 = 240.0;

/// A feature of the track at a time in seconds.
pub type Features<'a> = &'a dyn Fn(&str, f32) -> f32;

/// Each signal of a residual tabulated over a track.
#[derive(Clone, Debug)]
pub struct Tables {
    pub step_seconds: f32,
    /// One table per signal, sample `k` at time `k * step_seconds`.
    pub values: Vec<Vec<f32>>,
}

impl Tables {
    /// The signal at `time`, interpolated; held at the ends.
    pub fn read(&self, signal: usize, time: f32) -> f32 {
        let table = &self.values[signal];
        let position = (time / self.step_seconds).clamp(0.0, (table.len() - 1) as f32);
        let below = position.floor() as usize;
        let above = (below + 1).min(table.len() - 1);
        let fraction = position - below as f32;
        table[below] + (table[above] - table[below]) * fraction
    }
}

/// What the givens are worth.
#[derive(Clone, Copy)]
pub struct Inputs<'a> {
    /// The value of a declared given's component, by the given's name.
    pub givens: Givens<'a>,
    /// The signal time in a signal's program.
    pub time: f32,
    pub features: Features<'a>,
    pub tables: &'a Tables,
}

/// A declared given's component at the moment computed, by name and component.
pub type Givens<'a> = &'a dyn Fn(&str, usize) -> f32;

/// A filter's `track` realisation that failed.
pub type TabulateError = nagelfluh_module::RealisationError;

/// The value of every node computed, one entry per component; empty for nodes not computed.
pub type Values = Vec<Vec<f32>>;

/// Tabulates every signal over a track of `duration_seconds`, in order, so a signal can read
/// those before it: samples the signal's program, then runs the filter's `track` realisation.
pub fn tabulate(
    residual: &Residual,
    duration_seconds: f32,
    features: Features,
) -> Result<Tables, TabulateError> {
    let step_seconds = 1.0 / TABLE_RATE;
    let samples = (duration_seconds * TABLE_RATE).ceil() as usize + 1;
    let mut tables = Tables {
        step_seconds,
        values: Vec::new(),
    };
    let no_givens = |_: &str, _: usize| 0.0;
    for signal in &residual.signals {
        let input: Vec<f32> = (0..samples)
            .map(|k| {
                let time = k as f32 * step_seconds;
                let inputs = Inputs {
                    givens: &no_givens,
                    time,
                    features,
                    tables: &tables,
                };
                let values = evaluate(&signal.program, &inputs, Stage::Pixel);
                values[signal.program.result][0]
            })
            .collect();
        let mut arguments: Vec<Value> = signal
            .parameters
            .iter()
            .map(|&x| Value::scalar(x))
            .collect();
        arguments.insert(
            signal.signal_at,
            Value::Signal {
                step_seconds,
                values: input,
            },
        );
        let track = signal.filter.constant.realisations.track.as_ref();
        let compute = track.ok_or_else(|| TabulateError::Failed {
            declaration: signal.filter.name.clone(),
            message: "no track realisation".into(),
        })?;
        match (compute.compute)(&arguments)? {
            Value::Signal { values, .. } => tables.values.push(values),
            _ => {
                return Err(TabulateError::Failed {
                    declaration: signal.filter.name.clone(),
                    message: "result is not a signal".into(),
                });
            }
        }
    }
    Ok(tables)
}

/// Computes every node up to stage `last`, outside loop bodies in order and inside them as
/// often as the loop runs.
pub fn evaluate(program: &Program, inputs: &Inputs, last: Stage) -> Values {
    let scopes = program.scopes();
    let mut evaluation = Evaluation {
        program,
        inputs,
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
pub fn result(program: &Program, inputs: &Inputs) -> Vec<f32> {
    evaluate(program, inputs, Stage::Pixel).swap_remove(program.result)
}

struct Evaluation<'p, 'i> {
    program: &'p Program,
    inputs: &'i Inputs<'i>,
    scopes: &'p [Option<usize>],
    values: Values,
}

impl Evaluation<'_, '_> {
    fn node(&mut self, id: NodeId) {
        let node = &self.program.nodes[id];
        let child = |i: usize| &self.values[node.children[i]];
        let value = match &node.op {
            Op::Constant(x) => vec![*x],
            Op::Given(role) => self.given(role, id),
            // Arguments fit: the lowering checked their sizes.
            Op::Builtin(builtin) => {
                let arguments: Vec<&[f32]> = node
                    .children
                    .iter()
                    .map(|&c| self.values[c].as_slice())
                    .collect();
                builtin.apply(&arguments).unwrap_or_default()
            }
            Op::Tuple => node
                .children
                .iter()
                .flat_map(|&c| self.values[c].iter().copied())
                .collect(),
            Op::Component(i) => vec![child(0)[*i]],
            Op::Sample(feature) => vec![(self.inputs.features)(feature, child(0)[0])],
            Op::Filtered(signal) => vec![self.inputs.tables.read(*signal, child(0)[0])],
            Op::Iterate(loop_index) => self.run_loop(*loop_index, id),
        };
        self.values[id] = value;
    }

    fn given(&self, role: &Role, id: NodeId) -> Vec<f32> {
        match role {
            Role::Pixel {
                name, component, ..
            }
            | Role::Frame {
                name, component, ..
            } => {
                vec![(self.inputs.givens)(name, *component)]
            }
            Role::SignalTime => vec![self.inputs.time],
            // Set by the loop before each pass over its body.
            Role::LoopState { .. } => self.values[id].clone(),
        }
    }

    /// Runs the body `count` times from the initial state; the value is the final state.
    fn run_loop(&mut self, loop_index: usize, id: NodeId) -> Vec<f32> {
        let children = &self.program.nodes[id].children;
        let count = self.values[children[0]][0].max(0.0) as usize;
        let mut state: Vec<f32> = children[1..].iter().map(|&c| self.values[c][0]).collect();
        let body: Vec<NodeId> = (0..self.program.nodes.len())
            .filter(|&n| self.scopes[n] == Some(loop_index))
            .filter(|&n| !matches!(self.program.nodes[n].op, Op::Given(Role::LoopState { .. })))
            .collect();
        let the_loop = &self.program.loops[loop_index];
        for _ in 0..count {
            for (&given, &x) in the_loop.state.iter().zip(&state) {
                self.values[given] = vec![x];
            }
            for &n in &body {
                self.node(n);
            }
            state = the_loop.next.iter().map(|&n| self.values[n][0]).collect();
        }
        state
    }
}
