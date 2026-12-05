//! CPU evaluation of a residual program for values of its inputs: the frame stage at run time,
//! every stage in tests. Nodes outside loops are computed once, in order; a loop runs its body's
//! nodes as often as its count says. Also, once per edit, the whole-track values of a scene,
//! through a memo the host keeps, and the tabulation of its signals over a track, both of which
//! the frame stage reads. A value of a base type a constant computes per frame is kept beside
//! the numbers (`Frame::made`). Knows the residual program and module constants' realisations,
//! not WGSL: a function a constant is given comes from the caller. Over 300 lines: one evaluator and the tabulation it feeds.

use nagelfluh_module::Value;

pub use crate::handles::{TrackError, TrackInputs, TrackMemo};
use crate::{
    builtin::module_constant,
    handles::track_values,
    residual::{NodeId, Op, Program, Residual, SignalParameter, Stage},
};

/// Signals are tabulated at this rate, in samples per second, and read with linear
/// interpolation; four samples per frame at 60 frames per second.
pub const TABLE_RATE: f32 = 240.0;

/// The value of an input's component, by the source's name and the component.
pub type Givens<'a> = &'a dyn Fn(&str, usize) -> f32;

/// A feature of the track at a time in seconds, by the feature's name.
pub type Features<'a> = &'a dyn Fn(&str, f32) -> f32;

/// The value of every node computed, one entry per component; empty for nodes not computed.
pub type Values = Vec<Vec<f32>>;

/// `Program::functions[i]` as a constant receives it, from the numbers computed so far.
pub type Functions<'a> = &'a dyn Fn(usize, &Values) -> Option<Value>;

/// A frame: the numbers of every node up to the frame stage, and the value of every node that
/// is a value of a base type computed per frame.
#[derive(Clone, Debug, Default)]
pub struct Frame {
    pub values: Values,
    pub made: Vec<Option<Value>>,
}

fn no_functions(_: usize, _: &Values) -> Option<Value> {
    None
}

/// Each signal of a residual, filtered and tabulated over a track: sample `k` at time
/// `k * step_seconds`.
#[derive(Clone, Debug, PartialEq)]
pub struct Tables {
    pub step_seconds: f32,
    /// One table per `Residual::signals`, in order.
    pub values: Vec<Vec<f32>>,
    /// One value per `Residual::handles`, in order.
    pub handles: Vec<Value>,
}

/// No tables: a signal read without them is 0, a whole-track value read without them 0.
pub static NO_TABLES: Tables = Tables {
    step_seconds: 1.0 / TABLE_RATE,
    values: Vec::new(),
    handles: Vec::new(),
};

impl Tables {
    /// Signal `signal` at `time`, interpolated; held at the ends; 0 when it has no table.
    pub fn read(&self, signal: usize, time: f32) -> f32 {
        let Some(table) = self.values.get(signal).filter(|t| !t.is_empty()) else {
            return 0.0;
        };
        let last = (table.len() - 1) as f32;
        let position = (time / self.step_seconds).clamp(0.0, last);
        let below = position.floor() as usize;
        let above = (below + 1).min(table.len() - 1);
        let fraction = position - below as f32;
        table[below] + (table[above] - table[below]) * fraction
    }
}

/// What a program's inputs are worth.
#[derive(Clone, Copy)]
pub struct Inputs<'a> {
    pub givens: Givens<'a>,
    pub features: Features<'a>,
    pub tables: &'a Tables,
    /// The knobs' values by index; a knob beyond them reads its written value.
    pub knobs: &'a [f32],
}

fn no_givens(_: &str, _: usize) -> f32 {
    0.0
}

fn no_features(_: &str, _: f32) -> f32 {
    0.0
}

impl<'a> Inputs<'a> {
    /// The givens' values; every feature and signal 0, every knob at its written value.
    pub fn givens(givens: Givens<'a>) -> Inputs<'a> {
        Inputs {
            givens,
            features: &no_features,
            tables: &NO_TABLES,
            knobs: &[],
        }
    }
}

/// Tabulates every signal of `residual` over a track of `duration_seconds`, in order, so a
/// signal reads the tables before it: samples its program at each time with the features and
/// the knobs, then runs its filter, its knob parameters at `knobs` or their written values.
pub fn tabulate(
    residual: &Residual,
    duration_seconds: f32,
    features: Features,
    knobs: &[f32],
) -> Tables {
    let step_seconds = 1.0 / TABLE_RATE;
    let samples = (duration_seconds.max(0.0) * TABLE_RATE).ceil() as usize + 1;
    let mut tables = Tables {
        step_seconds,
        values: Vec::new(),
        handles: Vec::new(),
    };
    tabulate_signals(residual, samples, features, knobs, &mut tables);
    tables
}

/// `tabulate`, the whole-track values computed first, before the signals, which may read them:
/// each through `memo`, its inputs' values from `inputs`.
pub fn tabulate_with(
    residual: &Residual,
    duration_seconds: f32,
    features: Features,
    knobs: &[f32],
    inputs: TrackInputs,
    memo: &mut TrackMemo,
) -> Result<Tables, TrackError> {
    let step_seconds = 1.0 / TABLE_RATE;
    let samples = (duration_seconds.max(0.0) * TABLE_RATE).ceil() as usize + 1;
    let mut tables = Tables {
        step_seconds,
        values: Vec::new(),
        handles: track_values(&residual.handles, inputs, memo)?,
    };
    tabulate_signals(residual, samples, features, knobs, &mut tables);
    Ok(tables)
}

/// Tabulates each signal into `tables`, in order, so a signal reads the tables before it.
fn tabulate_signals(
    residual: &Residual,
    samples: usize,
    features: Features,
    knobs: &[f32],
    tables: &mut Tables,
) {
    let step_seconds = tables.step_seconds;
    for signal in &residual.signals {
        let input: Vec<f32> = (0..samples)
            .map(|k| {
                let inputs = Inputs {
                    givens: &no_givens,
                    features,
                    tables,
                    knobs,
                };
                let time = k as f32 * step_seconds;
                evaluate_at(&signal.program, &inputs, time, Stage::Pixel)[signal.program.result][0]
            })
            .collect();
        let parameters: Vec<f32> = signal
            .parameters
            .iter()
            .map(|parameter| match *parameter {
                SignalParameter::Number(x) => x,
                SignalParameter::Knob { index, value } => {
                    knobs.get(index).copied().unwrap_or(value)
                }
            })
            .collect();
        let values = signal.filter.run(&parameters, step_seconds, &input);
        tables.values.push(values);
    }
}

/// Computes every node outside loop bodies up to stage `last`, in order, and the bodies as
/// often as their loops run.
pub fn evaluate(program: &Program, inputs: &Inputs, last: Stage) -> Values {
    evaluate_at(program, inputs, 0.0, last)
}

/// `evaluate`, with the signal time of a signal's program at `signal_time`.
fn evaluate_at(program: &Program, inputs: &Inputs, signal_time: f32, last: Stage) -> Values {
    run(program, inputs, &no_functions, signal_time, last).values
}

/// The frame stage of `program`: its numbers, and the values of base types its constants
/// compute per frame, each given the functions it takes through `functions`.
pub fn frame(program: &Program, inputs: &Inputs, functions: Functions) -> Frame {
    run(program, inputs, functions, 0.0, Stage::Frame)
}

fn run(
    program: &Program,
    inputs: &Inputs,
    functions: Functions,
    signal_time: f32,
    last: Stage,
) -> Frame {
    let scopes = program.scopes();
    let mut evaluation = Evaluation {
        program,
        inputs,
        functions,
        signal_time,
        scopes: &scopes,
        values: vec![Vec::new(); program.nodes.len()],
        made: vec![None; program.nodes.len()],
    };
    for (id, node) in program.nodes.iter().enumerate() {
        if scopes[id].is_none() && node.stage <= last {
            evaluation.node(id);
        }
    }
    Frame {
        values: evaluation.values,
        made: evaluation.made,
    }
}

/// The value of the result, all stages computed.
pub fn result(program: &Program, inputs: &Inputs) -> Vec<f32> {
    evaluate(program, inputs, Stage::Pixel).swap_remove(program.result)
}

struct Evaluation<'p, 'i> {
    program: &'p Program,
    inputs: &'i Inputs<'i>,
    functions: Functions<'i>,
    signal_time: f32,
    scopes: &'p [Option<usize>],
    values: Values,
    made: Vec<Option<Value>>,
}

impl Evaluation<'_, '_> {
    fn node(&mut self, id: NodeId) {
        let node = &self.program.nodes[id];
        let child = |i: usize| self.values[node.children[i]][0];
        let value = match &node.op {
            Op::Constant(x) => vec![*x],
            Op::Input(input) => vec![(self.inputs.givens)(&input.name, input.component)],
            Op::Primitive(_) if node.op.holds_no_number() => {
                self.made[id] = self.make(id);
                Vec::new()
            }
            Op::Primitive(_) if node.children.iter().any(|&c| self.holds_no_number(c)) => {
                self.read_handles(id)
            }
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
            Op::Feature(name) => vec![(self.inputs.features)(name, child(0))],
            Op::Filtered(signal) => vec![self.inputs.tables.read(*signal, child(0))],
            Op::Knob { index, value } => {
                vec![self.inputs.knobs.get(*index).copied().unwrap_or(*value)]
            }
            Op::SignalTime => vec![self.signal_time],
            Op::Handle(_) | Op::Function(_) => Vec::new(),
        };
        self.values[id] = value;
    }

    fn holds_no_number(&self, id: NodeId) -> bool {
        self.program.nodes[id].op.holds_no_number()
    }

    /// The arguments of the primitive at `id` as a realisation receives them; `None` when one
    /// that is no number is not there (a whole-track value not computed, a function the caller
    /// does not give, a per-frame value that failed).
    fn arguments(&self, id: NodeId) -> Option<Vec<Value>> {
        let children = self.program.nodes[id].children.iter();
        children
            .map(|&c| match self.program.nodes[c].op {
                Op::Handle(i) => self.inputs.tables.handles.get(i).cloned(),
                Op::Function(i) => (self.functions)(i, &self.values),
                Op::Primitive(_) if self.holds_no_number(c) => self.made[c].clone(),
                _ => Some(Value::Number(
                    self.values[c].iter().map(|&x| f64::from(x)).collect(),
                )),
            })
            .collect()
    }

    /// The value of a base type the primitive at `id` computes per frame; `None` when an
    /// argument is not there or its realisation fails.
    fn make(&self, id: NodeId) -> Option<Value> {
        let Op::Primitive(primitive) = &self.program.nodes[id].op else {
            return None;
        };
        let arguments = self.arguments(id)?;
        module_constant(primitive.as_ref())?
            .compute_frame(&arguments)
            .ok()
    }

    /// A primitive reading values that are no numbers, by its CPU realisation: 0 when they
    /// are not there, NaN when it fails.
    fn read_handles(&self, id: NodeId) -> Vec<f32> {
        let node = &self.program.nodes[id];
        let Op::Primitive(primitive) = &node.op else {
            return Vec::new();
        };
        let Some(arguments) = self.arguments(id) else {
            return vec![0.0; node.width];
        };
        let computed = module_constant(primitive.as_ref()).map(|c| c.compute_values(&arguments));
        match computed {
            Some(Ok(numbers)) => numbers.into_iter().map(|x| x as f32).collect(),
            _ => vec![f32::NAN; node.width],
        }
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
