//! From a value to the residual program: one walk over the value, fused with hash-consing,
//! widths and staging. Sees values only through `crate::value`. A shared value is lowered once
//! (remembered by its id), and nodes are hash-consed by their op and children, so two equal
//! computed nodes built apart become one node without comparing them deeply: the walk is linear
//! in the number of distinct values. A loop is lowered once per loop: its state becomes nodes
//! the body is lowered over, its outputs components of its node. A filtered signal is lowered
//! once per signal, its program by a lowering of its own over the signal time; knobs and signals
//! are shared by every lowering of one value. Over 300 lines: one walk, a case per view.

use std::{
    collections::{BTreeSet, HashMap},
    ops::Range,
    sync::Arc,
};

use nagelfluh_module::Control;

use super::{
    Input, KnobEntry, Loop, LowerError, Node, NodeId, Op, Program, Signal, SignalParameter, Stage,
};
use crate::{
    kernel::{Filter, Primitive, deep},
    value::{Setting, Value, View},
};

/// An input's component and the stage its numbers are known at, by the unknown's identity.
#[derive(Clone, Debug)]
pub struct Bound {
    pub input: Input,
    pub stage: Stage,
}

/// A value lowered: its program, the signals it filters and the knobs it reads.
#[derive(Clone, Debug)]
pub struct Lowered {
    pub program: Program,
    pub signals: Vec<Signal>,
    pub knobs: Vec<KnobEntry>,
}

/// The program of `value`, its inputs bound by `inputs`.
pub fn lower(value: &Value, inputs: &HashMap<u64, Bound>) -> Result<Lowered, LowerError> {
    let mut shared = Shared::default();
    let (program, _) = Lowering::new(inputs, None, &mut shared).run(value)?;
    Ok(Lowered {
        program,
        signals: shared.signals,
        knobs: shared.knobs,
    })
}

/// What every lowering of one value shares: the signals and the knobs.
#[derive(Default)]
struct Shared {
    signals: Vec<Signal>,
    /// The index of each signal, by its id.
    signal_of: HashMap<usize, usize>,
    knobs: Vec<KnobEntry>,
    /// The index of each knob, by where it is written.
    knob_of: HashMap<Range<usize>, usize>,
    /// Every signal remembered by id, kept alive so no id is reused.
    alive: Vec<Value>,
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
    /// The state node of each unknown a loop's body is lowered over.
    state_of: HashMap<u64, NodeId>,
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
        }
    }

    /// The program of `value` and the knobs it reads.
    fn run(mut self, value: &Value) -> Result<(Program, BTreeSet<usize>), LowerError> {
        let result = self.lower(value)?;
        let program = Program {
            nodes: self.nodes,
            result,
            loops: self.loops,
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
            View::Input(identity) => self.lower_input(identity),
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
            View::Filtered {
                signal_id,
                filter,
                parameters,
                signal,
                signal_time,
                time,
            } => {
                let time = self.time(&time, filter.name())?;
                let index = match self.shared.signal_of.get(&signal_id) {
                    Some(&index) => index,
                    None => self.lower_signal(filter, &parameters, &signal, signal_time)?,
                };
                let stage = self.nodes[time].stage.max(Stage::Frame);
                Ok(self.push(Op::Filtered(index), vec![time], 1, stage))
            }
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
        Ok(self.push(Op::Tuple, children.clone(), children.len(), stage))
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

    /// The node of the primitive on its arguments, and of the component taken from it; a
    /// primitive the host supplies is a feature read at its argument.
    fn lower_computed(
        &mut self,
        primitive: Arc<dyn Primitive>,
        arguments: &[Value],
        component: Option<usize>,
    ) -> Result<NodeId, LowerError> {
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
        let stage = self.stage_of(&children);
        let whole = self.push(Op::Primitive(primitive), children, width, stage);
        Ok(match component {
            Some(k) if width > 1 => self.push(Op::Component(k), vec![whole], 1, stage),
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
