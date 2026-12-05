//! From a value to the residual program: one walk over the value, fused with hash-consing,
//! widths and staging. Sees values only through `crate::value`. A shared value is lowered once
//! (remembered by its id), and nodes are hash-consed by their op and children, so two equal
//! computed nodes built apart become one node without comparing them deeply: the walk is linear
//! in the number of distinct values. A loop is lowered once per loop: its state becomes nodes
//! the body is lowered over, its outputs components of its node. A filtered signal is lowered
//! once per signal, its program by a lowering of its own over the signal time; knobs, signals
//! and whole-track values are shared by every lowering of one value. A whole-track value (an
//! input of a base type, or a primitive whose result is one) is a `TrackSource`, made once per
//! structure, and an `Op::Handle` node; a primitive reading one runs per frame at the earliest.
//! A function a primitive is given is lowered once, over pixel inputs of its own, into
//! `Program::functions`.
//! Over 300 lines: one walk, a case per view.

use std::{
    collections::{BTreeSet, HashMap},
    ops::Range,
    sync::Arc,
};

use nagelfluh_module::Control;

use super::{
    Function, Input, KnobEntry, Loop, LowerError, Node, NodeId, Op, Parameter, Program, Scalar,
    Signal, SignalParameter, Stage, TrackArgument, TrackSource,
};
use crate::{
    kernel::{Filter, Primitive, deep},
    value::{Setting, Value, View},
};

/// The name of the one parameter of a function a primitive is given, in its WGSL.
const FUNCTION_PARAMETER: &str = "x";

/// An input's component and the stage its numbers are known at, by the unknown's identity.
#[derive(Clone, Debug)]
pub struct Bound {
    pub input: Input,
    pub stage: Stage,
}

/// A value lowered: its program, the signals it filters, the knobs and the whole-track values
/// it reads.
#[derive(Clone, Debug)]
pub struct Lowered {
    pub program: Program,
    pub signals: Vec<Signal>,
    pub knobs: Vec<KnobEntry>,
    pub handles: Vec<TrackSource>,
    /// The name each node is bound to, among `named`, the first that is.
    pub names: Vec<(NodeId, Arc<str>)>,
}

/// The program of `value`, its inputs bound by `inputs`, and the node each of `named` is,
/// when `value` holds it: a value shared with `value`, not lowered on its own.
pub fn lower(
    value: &Value,
    inputs: &HashMap<u64, Bound>,
    named: &[(Arc<str>, Value)],
) -> Result<Lowered, LowerError> {
    let mut shared = Shared::default();
    let mut lowering = Lowering::new(inputs, None, &mut shared);
    let result = lowering.lower(value)?;
    let mut names: Vec<(NodeId, Arc<str>)> = Vec::new();
    for (name, named) in named {
        let node = lowering.by_id.get(&named.id()).copied();
        if let Some(node) = node.filter(|n| names.iter().all(|(m, _)| m != n)) {
            names.push((node, name.clone()));
        }
    }
    let program = Program {
        nodes: lowering.nodes,
        result,
        loops: lowering.loops,
        functions: lowering.functions,
    };
    Ok(Lowered {
        program,
        signals: shared.signals,
        knobs: shared.knobs,
        handles: shared.handles,
        names,
    })
}

/// What every lowering of one value shares: the signals, the knobs and the whole-track values.
#[derive(Default)]
struct Shared {
    handles: Vec<TrackSource>,
    /// The index of each whole-track value, by its structure.
    handle_of: HashMap<HandleKey, usize>,
    signals: Vec<Signal>,
    /// The index of each signal, by its id.
    signal_of: HashMap<usize, usize>,
    knobs: Vec<KnobEntry>,
    /// The index of each knob, by where it is written.
    knob_of: HashMap<Range<usize>, usize>,
    /// Every signal remembered by id, kept alive so no id is reused.
    alive: Vec<Value>,
}

/// The structure of a whole-track value, for making it once.
#[derive(Hash, PartialEq, Eq)]
enum HandleKey {
    Input(Input),
    Apply(String, Vec<ArgumentKey>),
}

#[derive(Hash, PartialEq, Eq)]
enum ArgumentKey {
    Numbers(Vec<u32>),
    Handle(usize),
}

/// The part of a node that is not its children, for hash-consing.
#[derive(Hash, PartialEq, Eq, Clone, Debug)]
enum Key {
    Constant(u32),
    Input(Input),
    Primitive(String),
    Tuple,
    Component(usize),
    Iterate(usize),
    LoopState(usize, usize),
    Feature(Arc<str>),
    Filtered(usize),
    Knob(usize),
    SignalTime,
    Handle(usize),
    Function(usize),
}

fn key(op: &Op) -> Key {
    match op {
        Op::Constant(x) => Key::Constant(x.to_bits()),
        Op::Input(input) => Key::Input(input.clone()),
        Op::Primitive(primitive) => Key::Primitive(primitive.name().to_owned()),
        Op::Tuple => Key::Tuple,
        Op::Component(i) => Key::Component(*i),
        Op::Iterate(i) => Key::Iterate(*i),
        Op::LoopState {
            loop_index,
            component,
        } => Key::LoopState(*loop_index, *component),
        Op::Feature(name) => Key::Feature(name.clone()),
        Op::Filtered(i) => Key::Filtered(*i),
        Op::Knob { index, .. } => Key::Knob(*index),
        Op::SignalTime => Key::SignalTime,
        Op::Handle(i) => Key::Handle(*i),
        Op::Function(i) => Key::Function(*i),
    }
}

struct Lowering<'i, 's> {
    inputs: &'i HashMap<u64, Bound>,
    /// In a signal's program: the identity of the signal time. Such a program reads no input.
    signal_time: Option<u64>,
    shared: &'s mut Shared,
    /// The knobs this program reads.
    knobs_read: BTreeSet<usize>,
    nodes: Vec<Node>,
    by_id: HashMap<usize, NodeId>,
    by_structure: HashMap<(Key, Vec<NodeId>), NodeId>,
    /// Every value remembered by id, kept alive so no id is reused.
    alive: Vec<Value>,
    loops: Vec<Loop>,
    /// The node of each loop, by the loop's id.
    loops_made: HashMap<usize, NodeId>,
    /// The node of each unknown a loop's body or a function is lowered over: a loop's state, a
    /// function's pixel input.
    state_of: HashMap<u64, NodeId>,
    functions: Vec<Function>,
}

impl<'i, 's> Lowering<'i, 's> {
    fn new(
        inputs: &'i HashMap<u64, Bound>,
        signal_time: Option<u64>,
        shared: &'s mut Shared,
    ) -> Self {
        Lowering {
            inputs,
            signal_time,
            shared,
            knobs_read: BTreeSet::new(),
            nodes: Vec::new(),
            by_id: HashMap::new(),
            by_structure: HashMap::new(),
            alive: Vec::new(),
            loops: Vec::new(),
            loops_made: HashMap::new(),
            state_of: HashMap::new(),
            functions: Vec::new(),
        }
    }

    /// The program of `value` and the knobs it reads.
    fn run(mut self, value: &Value) -> Result<(Program, BTreeSet<usize>), LowerError> {
        let result = self.lower(value)?;
        let program = Program {
            nodes: self.nodes,
            result,
            loops: self.loops,
            functions: self.functions,
        };
        Ok((program, self.knobs_read))
    }

    fn lower(&mut self, value: &Value) -> Result<NodeId, LowerError> {
        if let Some(&id) = self.by_id.get(&value.id()) {
            return Ok(id);
        }
        let id = deep(|| self.lower_view(value))?;
        self.by_id.insert(value.id(), id);
        self.alive.push(value.clone());
        Ok(id)
    }

    fn lower_view(&mut self, value: &Value) -> Result<NodeId, LowerError> {
        match value.view() {
            View::Number(x) => Ok(self.push(Op::Constant(x), vec![], 1, Stage::Constant)),
            View::Input(identity) => {
                let id = self.lower_input(identity)?;
                if value.is_int() {
                    self.nodes[id].scalar = Scalar::Int;
                }
                Ok(id)
            }
            View::Handle(identity) => self.lower_handle_input(identity),
            View::Tuple(atoms) => self.lower_tuple(&atoms, value),
            View::Computed {
                primitive,
                arguments,
                component,
            } => self.lower_computed(primitive, &arguments, component),
            View::Loop {
                loop_id,
                component,
                count,
                initial,
                next,
                state,
            } => {
                let made = self.loops_made.get(&loop_id).copied();
                let iterate = match made {
                    Some(iterate) => iterate,
                    None => self.lower_loop(&count, &initial, &next, &state)?,
                };
                self.loops_made.insert(loop_id, iterate);
                Ok(self.push(Op::Component(component), vec![iterate], 1, Stage::Pixel))
            }
            View::Knob {
                span,
                value,
                settings,
            } => {
                let index = self.knob(span, value, &settings)?;
                Ok(self.push(Op::Knob { index, value }, vec![], 1, Stage::Frame))
            }
            View::Opened { value, inputs } => self.lower_function(&value, &inputs),
            View::Function(found) => Err(LowerError::Function { found }),
            View::Sum(found) => Err(LowerError::Sum { found }),
            View::Other(found) => Err(LowerError::NotANumber { found }),
        }
    }

    /// Adds a node, or finds the one with the same op and children.
    fn push(&mut self, op: Op, children: Vec<NodeId>, width: usize, stage: Stage) -> NodeId {
        let structure = (key(&op), children);
        if let Some(&id) = self.by_structure.get(&structure) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(Node {
            op,
            children: structure.1.clone(),
            width,
            stage,
            scalar: Scalar::Float,
        });
        self.by_structure.insert(structure, id);
        id
    }

    /// The latest stage among the children, `Constant` for none.
    fn stage_of(&self, children: &[NodeId]) -> Stage {
        children
            .iter()
            .map(|&c| self.nodes[c].stage)
            .max()
            .unwrap_or(Stage::Constant)
    }

    fn lower_input(&mut self, identity: u64) -> Result<NodeId, LowerError> {
        if let Some(&state) = self.state_of.get(&identity) {
            return Ok(state);
        }
        match self.signal_time {
            Some(time) if time == identity => {
                return Ok(self.push(Op::SignalTime, vec![], 1, Stage::Track));
            }
            Some(_) => return Err(LowerError::SignalReadsInput { identity }),
            None => {}
        }
        let bound = self
            .inputs
            .get(&identity)
            .ok_or(LowerError::Unbound { identity })?;
        let Bound { input, stage } = bound.clone();
        Ok(self.push(Op::Input(input), vec![], 1, stage))
    }

    fn lower_tuple(&mut self, atoms: &[Value], value: &Value) -> Result<NodeId, LowerError> {
        if atoms.is_empty() {
            let found = value.describe();
            return Err(LowerError::NotANumber { found });
        }
        let children = atoms
            .iter()
            .map(|a| self.lower(a))
            .collect::<Result<Vec<_>, _>>()?;
        let stage = self.stage_of(&children);
        let id = self.push(Op::Tuple, children.clone(), children.len(), stage);
        if children
            .iter()
            .all(|&c| self.nodes[c].scalar == Scalar::Int)
        {
            self.nodes[id].scalar = Scalar::Int;
        }
        Ok(id)
    }

    /// The node of a loop: its count and initial state outside, its state nodes, and its body
    /// lowered over them. Every loop runs per pixel.
    fn lower_loop(
        &mut self,
        count: &Value,
        initial: &[Value],
        next: &[Value],
        state: &[u64],
    ) -> Result<NodeId, LowerError> {
        let count = self.lower(count)?;
        let initial = self.scalars(initial)?;
        if self.nodes[count].width != 1 {
            let widths = vec![self.nodes[count].width];
            let primitive = "iterate".to_owned();
            return Err(LowerError::Mismatch { primitive, widths });
        }
        let loop_index = self.loops.len();
        self.loops.push(Loop::default());
        let state_nodes: Vec<NodeId> = (0..state.len())
            .map(|component| {
                let op = Op::LoopState {
                    loop_index,
                    component,
                };
                self.push(op, vec![], 1, Stage::Pixel)
            })
            .collect();
        for (&identity, &node) in state.iter().zip(&state_nodes) {
            self.state_of.insert(identity, node);
        }
        let next = self.scalars(next)?;
        self.loops[loop_index] = Loop {
            state: state_nodes,
            next,
        };
        let children = std::iter::once(count).chain(initial).collect();
        Ok(self.push(Op::Iterate(loop_index), children, state.len(), Stage::Pixel))
    }

    /// The node of a function a primitive is given: its inputs become pixel inputs of its own,
    /// one parameter as wide as there are, and its value is lowered over them.
    fn lower_function(&mut self, value: &Value, inputs: &[u64]) -> Result<NodeId, LowerError> {
        let index = self.functions.len();
        let label: Arc<str> = format!("function {index}").into();
        let name: Arc<str> = FUNCTION_PARAMETER.into();
        let width = inputs.len();
        for (component, &identity) in inputs.iter().enumerate() {
            let input = Input {
                label: label.clone(),
                name: name.clone(),
                component,
                width,
            };
            let node = self.push(Op::Input(input), vec![], 1, Stage::Pixel);
            self.state_of.insert(identity, node);
        }
        let result = self.lower(value)?;
        let parameter = Parameter {
            name: FUNCTION_PARAMETER.to_owned(),
            width,
        };
        self.functions.push(Function {
            result,
            parameters: vec![parameter],
        });
        Ok(self.push(Op::Function(index), vec![], 1, Stage::Constant))
    }

    /// Nodes of values that are one number each.
    fn scalars(&mut self, values: &[Value]) -> Result<Vec<NodeId>, LowerError> {
        values.iter().map(|v| self.lower(v)).collect()
    }

    /// The node of the time a feature or a signal is read at: known per frame at the latest.
    fn time(&mut self, time: &Value, what: &str) -> Result<NodeId, LowerError> {
        let node = self.lower(time)?;
        if self.nodes[node].stage == Stage::Pixel {
            let what = what.to_owned();
            return Err(LowerError::TimeOfPixel { what });
        }
        Ok(node)
    }

    /// The index of the knob written at `span`, made at the first read.
    fn knob(
        &mut self,
        span: Range<usize>,
        value: f32,
        settings: &[(String, Setting)],
    ) -> Result<usize, LowerError> {
        let index = match self.shared.knob_of.get(&span) {
            Some(&index) => index,
            None => {
                let index = self.shared.knobs.len();
                let control = control(settings)?;
                self.shared.knobs.push(KnobEntry {
                    span: span.clone(),
                    value,
                    control,
                });
                self.shared.knob_of.insert(span, index);
                index
            }
        };
        self.knobs_read.insert(index);
        Ok(index)
    }

    /// A filter's signal read at a time: the arguments are the filter's numbers, the signal as
    /// a function of its time, and the time.
    fn lower_filtered(
        &mut self,
        filter: Arc<dyn Filter>,
        arguments: &[Value],
    ) -> Result<NodeId, LowerError> {
        let no_signal = |found: &Value| LowerError::NotANumber {
            found: found.describe(),
        };
        let [parameters @ .., signal, time] = arguments else {
            let primitive = filter.name().to_owned();
            let widths = vec![1; arguments.len()];
            return Err(LowerError::Mismatch { primitive, widths });
        };
        let View::Opened { value, inputs } = signal.view() else {
            return Err(no_signal(signal));
        };
        let [signal_time] = inputs[..] else {
            return Err(no_signal(signal));
        };
        let time = self.time(time, filter.name())?;
        let index = match self.shared.signal_of.get(&value.id()) {
            Some(&index) => index,
            None => self.lower_signal(filter, parameters, &value, signal_time)?,
        };
        let stage = self.nodes[time].stage.max(Stage::Frame);
        Ok(self.push(Op::Filtered(index), vec![time], 1, stage))
    }

    /// The signal of a filter: its parameters, and its program lowered on its own over the
    /// signal time.
    fn lower_signal(
        &mut self,
        filter: Arc<dyn Filter>,
        parameters: &[Value],
        signal: &Value,
        signal_time: u64,
    ) -> Result<usize, LowerError> {
        let mut knobs = BTreeSet::new();
        let mut numbers = Vec::new();
        for parameter in parameters {
            numbers.push(match parameter.view() {
                View::Number(x) => SignalParameter::Number(x),
                View::Knob {
                    span,
                    value,
                    settings,
                } => {
                    let index = self.knob(span, value, &settings)?;
                    knobs.insert(index);
                    SignalParameter::Knob { index, value }
                }
                _ => {
                    let found = parameter.describe();
                    return Err(LowerError::NotANumber { found });
                }
            });
        }
        let lowering = Lowering::new(self.inputs, Some(signal_time), &mut *self.shared);
        let (program, read) = lowering.run(signal)?;
        knobs.extend(read);
        let index = self.shared.signals.len();
        self.shared.signals.push(Signal {
            filter,
            parameters: numbers,
            program,
            knobs: knobs.into_iter().collect(),
        });
        self.shared.signal_of.insert(signal.id(), index);
        self.shared.alive.push(signal.clone());
        Ok(index)
    }

    /// The handle node of an input of a base type, bound by its source.
    fn lower_handle_input(&mut self, identity: u64) -> Result<NodeId, LowerError> {
        let bound = self
            .inputs
            .get(&identity)
            .ok_or(LowerError::Unbound { identity })?;
        let input = bound.input.clone();
        Ok(self.handle(HandleKey::Input(input.clone()), TrackSource::Input(input)))
    }

    /// The handle node of a primitive whose result is a whole-track value: its arguments are
    /// numbers known at evaluation and whole-track values.
    fn lower_apply(
        &mut self,
        primitive: Arc<dyn Primitive>,
        arguments: &[Value],
    ) -> Result<NodeId, LowerError> {
        let mut described = Vec::new();
        let mut keys = Vec::new();
        for argument in arguments {
            let node = self.lower(argument)?;
            let described_argument = self.track_argument(node).ok_or_else(|| {
                let found = argument.describe();
                LowerError::NotPerEdit { found }
            })?;
            keys.push(match &described_argument {
                TrackArgument::Numbers(x) => {
                    ArgumentKey::Numbers(x.iter().map(|v| v.to_bits()).collect())
                }
                TrackArgument::Handle(i) => ArgumentKey::Handle(*i),
            });
            described.push(described_argument);
        }
        let key = HandleKey::Apply(primitive.name().to_owned(), keys);
        let source = TrackSource::Apply {
            primitive,
            arguments: described,
        };
        Ok(self.handle(key, source))
    }

    /// A lowered argument of a whole-track computation: a handle, or numbers that are constant.
    fn track_argument(&self, node: NodeId) -> Option<TrackArgument> {
        let constant = |id: NodeId| match self.nodes[id].op {
            Op::Constant(x) => Some(x),
            _ => None,
        };
        let node_of = &self.nodes[node];
        match &node_of.op {
            Op::Handle(i) => Some(TrackArgument::Handle(*i)),
            Op::Constant(x) => Some(TrackArgument::Numbers(vec![*x])),
            Op::Tuple => {
                let numbers: Option<Vec<f32>> =
                    node_of.children.iter().map(|&c| constant(c)).collect();
                numbers.map(TrackArgument::Numbers)
            }
            _ => None,
        }
    }

    /// The node of the whole-track value of `key`, its source added at the first.
    fn handle(&mut self, key: HandleKey, source: TrackSource) -> NodeId {
        let index = match self.shared.handle_of.get(&key) {
            Some(&index) => index,
            None => {
                let index = self.shared.handles.len();
                self.shared.handles.push(source);
                self.shared.handle_of.insert(key, index);
                index
            }
        };
        self.push(Op::Handle(index), vec![], 1, Stage::Track)
    }

    /// The node of the primitive on its arguments, and of the component taken from it; a
    /// primitive the host supplies is a feature read at its argument; one whose result is a
    /// whole-track value a handle; one whose result is a value of a base type computed per
    /// frame, or that reads a value that is no number (a whole-track value, such a result, a
    /// function), runs per frame.
    fn lower_computed(
        &mut self,
        primitive: Arc<dyn Primitive>,
        arguments: &[Value],
        component: Option<usize>,
    ) -> Result<NodeId, LowerError> {
        let opaque = primitive.result_type().is_some();
        if opaque && primitive.per_edit() {
            return self.lower_apply(primitive, arguments);
        }
        if let Some(filter) = primitive.filter() {
            return self.lower_filtered(filter, arguments);
        }
        if primitive.supplied()
            && let [time] = arguments
        {
            let time = self.time(time, primitive.name())?;
            let stage = self.nodes[time].stage.max(Stage::Frame);
            let feature = Op::Feature(primitive.name().into());
            return Ok(self.push(feature, vec![time], 1, stage));
        }
        let children = arguments
            .iter()
            .map(|a| self.lower(a))
            .collect::<Result<Vec<_>, _>>()?;
        let widths: Vec<usize> = children.iter().map(|&c| self.nodes[c].width).collect();
        let width = primitive
            .result_width(&widths)
            .ok_or_else(|| LowerError::Mismatch {
                primitive: primitive.name().to_owned(),
                widths,
            })?;
        let mut stage = self.stage_of(&children);
        let reads_handle = children.iter().any(|&c| self.nodes[c].op.holds_no_number());
        if reads_handle || opaque {
            if stage == Stage::Pixel {
                let what = primitive.name().to_owned();
                return Err(LowerError::TimeOfPixel { what });
            }
            stage = stage.max(Stage::Frame);
        }
        let int_result = primitive.returns_int()
            || (primitive.preserves_int()
                && children.iter().all(|&c| {
                    self.nodes[c].scalar == Scalar::Int
                        || matches!(self.nodes[c].op, Op::Constant(x) if crate::kernel::is_whole(f64::from(x)))
                }));
        let whole = self.push(Op::Primitive(primitive), children, width, stage);
        if int_result {
            self.nodes[whole].scalar = Scalar::Int;
        }
        Ok(match component {
            Some(k) if width > 1 => {
                let id = self.push(Op::Component(k), vec![whole], 1, stage);
                if int_result {
                    self.nodes[id].scalar = Scalar::Int;
                }
                id
            }
            _ => whole,
        })
    }
}

/// The control of a knob from its settings as written.
fn control(settings: &[(String, Setting)]) -> Result<Control, LowerError> {
    let mut control = Control::default();
    for (name, setting) in settings {
        let wrong = || LowerError::KnobSetting { name: name.clone() };
        match (name.as_str(), setting) {
            ("min", Setting::Number(x)) => control.minimum = Some(*x),
            ("max", Setting::Number(x)) => control.maximum = Some(*x),
            ("step", Setting::Number(x)) => control.step = Some(*x),
            ("unit", Setting::Text(t)) => control.unit = Some(t.clone()),
            ("label", Setting::Text(t)) => control.label = Some(t.clone()),
            _ => return Err(wrong()),
        }
    }
    Ok(control)
}
