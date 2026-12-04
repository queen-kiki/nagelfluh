//! From a value to the residual program: a walk over the value, fused with hash-consing, typing
//! (widths) and staging. Sees values only through `crate::value`. A shared value is lowered once
//! (remembered by its id), and nodes are hash-consed by structure.
//! Over 300 lines: one walk over the symbols lowering knows, each a short function.

use std::{collections::HashMap, ops::Range, sync::Arc};

use nagelfluh_module::{Type, Width};

use super::{
    KnobEntry, Loop, LowerError, Node, NodeId, Op, Program, Residual, Signal, Stage, TrackArgument,
    TrackSource,
};
use crate::{
    builtin::Builtin,
    given::Role,
    signal::Filtered,
    value::{Neutral, Value, View},
};

type Span = Option<Range<usize>>;

/// The program of a distance: a term whose value has one component.
pub fn lower_scene(value: &Value) -> Result<Residual, LowerError> {
    let residual = lower_value(value)?;
    let result = &residual.program.nodes[residual.program.result];
    if result.width != 1 {
        let span = result.span.clone();
        return Err(LowerError::NotADistance {
            width: result.width,
            span,
        });
    }
    Ok(residual)
}

/// The program of a term whose value may have any number of components.
pub fn lower_value(value: &Value) -> Result<Residual, LowerError> {
    let mut shared = Shared::default();
    let mut lowering = Lowering::new(Mode::Scene, &mut shared);
    let result = lowering.lower(value, &None)?;
    let program = lowering.finish(result);
    Ok(Residual {
        program,
        signals: shared.signals,
        tracks: shared.tracks,
        knobs: shared.knobs,
    })
}

/// What the programs of one scene share: its signals and its whole-track values.
#[derive(Default)]
struct Shared {
    signals: Vec<Signal>,
    tracks: Vec<TrackSource>,
    knobs: Vec<KnobEntry>,
}

/// Which givens a program may read.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Mode {
    /// The distance: `p`, `t`, loop state.
    Scene,
    /// A signal to be tabulated: the signal time only.
    Signal,
}

/// The part of a node that is not its children, for hash-consing.
#[derive(Hash, PartialEq, Eq, Clone, Debug)]
enum Key {
    Constant(u32),
    Given(Role),
    Builtin(String),
    Tuple,
    Component(usize),
    Iterate(usize),
    Sample(Arc<str>),
    Filtered(usize),
    Handle(usize),
    Knob(usize),
}

fn key(op: &Op) -> Key {
    match op {
        Op::Constant(x) => Key::Constant(x.to_bits()),
        Op::Given(role) => Key::Given(role.clone()),
        Op::Builtin(b) => Key::Builtin(b.name.clone()),
        Op::Tuple => Key::Tuple,
        Op::Component(i) => Key::Component(*i),
        Op::Iterate(i) => Key::Iterate(*i),
        Op::Sample(name) => Key::Sample(name.clone()),
        Op::Filtered(i) => Key::Filtered(*i),
        Op::Handle(i) => Key::Handle(*i),
        Op::Knob { index, .. } => Key::Knob(*index),
    }
}

struct Lowering<'s> {
    mode: Mode,
    nodes: Vec<Node>,
    loops: Vec<Loop>,
    by_address: HashMap<usize, NodeId>,
    by_structure: HashMap<(Key, Vec<NodeId>), NodeId>,
    /// Every value remembered by id, kept alive so no id is reused.
    alive: Vec<Value>,
    /// Each loop by what makes it: count, initial state, function, and its iterate node.
    loops_made: Vec<(NodeId, Vec<NodeId>, usize, NodeId)>,
    shared: &'s mut Shared,
}

impl<'s> Lowering<'s> {
    fn new(mode: Mode, shared: &'s mut Shared) -> Self {
        Lowering {
            mode,
            nodes: Vec::new(),
            loops: Vec::new(),
            by_address: HashMap::new(),
            by_structure: HashMap::new(),
            alive: Vec::new(),
            loops_made: Vec::new(),
            shared,
        }
    }

    fn finish(self, result: NodeId) -> Program {
        Program {
            nodes: self.nodes,
            result,
            loops: self.loops,
        }
    }

    /// The node of a value. `span` is where the nearest enclosing written value is.
    fn lower(&mut self, value: &Value, span: &Span) -> Result<NodeId, LowerError> {
        if let Some(&id) = self.by_address.get(&value.id()) {
            return Ok(id);
        }
        let span = value.span().or_else(|| span.clone());
        let id = crate::kernel::deep(|| self.lower_view(value, &span))?;
        self.by_address.insert(value.id(), id);
        self.alive.push(value.clone());
        Ok(id)
    }

    fn lower_view(&mut self, value: &Value, span: &Span) -> Result<NodeId, LowerError> {
        let span_of = || span.clone();
        match value.view() {
            View::Number(x) => Ok(self.push(Op::Constant(x), vec![], 1, Stage::Constant, span)),
            View::Tuple(elements) => self.lower_tuple(&elements, span),
            // A box only keeps a tuple from flattening; the program sees its contents.
            View::Boxed(contents) => self.lower(&contents, span),
            View::Closure { name } => {
                let name = name.as_deref().unwrap_or("λ").to_string();
                Err(LowerError::Function {
                    name,
                    span: span_of(),
                })
            }
            View::Neutral(neutral) => self.lower_neutral(neutral, value, span),
        }
    }

    fn lower_neutral(
        &mut self,
        neutral: Neutral,
        // Printed only for an error: printing every node made lowering cubic in the program.
        value: &Value,
        span: &Span,
    ) -> Result<NodeId, LowerError> {
        match neutral {
            Neutral::Given(role) => self.lower_given(role, value, span),
            Neutral::Builtin(builtin, arguments) => self.lower_prim(builtin, &arguments, span),
            Neutral::Project(tuple, index) => self.lower_projection(&tuple, &index, span),
            Neutral::Field(record, label) => self.lower_field(&record, &label, span),
            Neutral::Iterate {
                count,
                function,
                init,
            } => self.lower_loop(&count, &function, &init, span),
            Neutral::Sample(feature, time) => self.lower_sample(feature, &time, span),
            Neutral::Filtered(filter, children) => self.lower_filtered(filter, &children, span),
            Neutral::Knob {
                value,
                whole,
                span: place,
                overrides,
            } => Ok(self.knob_node(value, whole, place, overrides, span)),
            Neutral::Applied(head) => Err(LowerError::NotAFunction {
                head,
                span: span.clone(),
            }),
            Neutral::Other(term) => Err(LowerError::NotAValue {
                term,
                span: span.clone(),
            }),
        }
    }

    /// Adds a node, or finds the one with the same op and children.
    fn push(
        &mut self,
        op: Op,
        children: Vec<NodeId>,
        width: usize,
        stage: Stage,
        span: &Span,
    ) -> NodeId {
        let structure = (key(&op), children);
        if let Some(&id) = self.by_structure.get(&structure) {
            return id;
        }
        let id = self.nodes.len();
        let children = structure.1.clone();
        self.nodes.push(Node {
            op,
            children,
            width,
            stage,
            span: span.clone(),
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

    fn lower_all(&mut self, values: &[Value], span: &Span) -> Result<Vec<NodeId>, LowerError> {
        values.iter().map(|v| self.lower(v, span)).collect()
    }

    fn lower_given(
        &mut self,
        role: Role,
        value: &Value,
        span: &Span,
    ) -> Result<NodeId, LowerError> {
        let stage = match (self.mode, &role) {
            (Mode::Scene, Role::Pixel { .. }) => Stage::Pixel,
            (Mode::Scene, Role::Frame { .. }) => Stage::Frame,
            (Mode::Signal, Role::SignalTime) => Stage::Track,
            (_, Role::LoopState { .. }) => Stage::Pixel,
            (_, Role::Track { name, ty }) => {
                let source = TrackSource::Given {
                    name: name.clone(),
                    ty: ty.clone(),
                };
                return Ok(self.track_node(source, span));
            }
            _ => {
                return Err(LowerError::Given {
                    name: value.describe(),
                    span: span.clone(),
                });
            }
        };
        Ok(self.push(Op::Given(role), vec![], 1, stage, span))
    }

    fn lower_tuple(&mut self, elements: &[Value], span: &Span) -> Result<NodeId, LowerError> {
        if elements.is_empty() {
            return Err(LowerError::NotAValue {
                term: "()".into(),
                span: span.clone(),
            });
        }
        let children = self.lower_all(elements, span)?;
        let width = children.iter().map(|&c| self.nodes[c].width).sum();
        let stage = self.stage_of(&children);
        Ok(self.push(Op::Tuple, children, width, stage, span))
    }

    fn lower_prim(
        &mut self,
        builtin: Arc<Builtin>,
        arguments: &[Value],
        span: &Span,
    ) -> Result<NodeId, LowerError> {
        let realisations = &builtin.constant.realisations;
        if realisations.track.is_some() && realisations.frame.is_none() {
            return self.lower_track(builtin, arguments, span);
        }
        let children = self.lower_all(arguments, span)?;
        self.plug_knobs(&builtin, &children);
        let width = self.builtin_width(&builtin, &children, span)?;
        let stage = self.stage_of(&children);
        let reads_track = children
            .iter()
            .any(|&c| matches!(self.nodes[c].op, Op::Handle(_)));
        if reads_track && stage == Stage::Pixel {
            let what = builtin.name.clone();
            return Err(LowerError::TimeOfPosition {
                what,
                span: span.clone(),
            });
        }
        Ok(self.push(Op::Builtin(builtin), children, width, stage, span))
    }

    /// The width of a builtin's result from its children: numbers by their widths, whole-track
    /// values by their types.
    fn builtin_width(
        &self,
        builtin: &Builtin,
        children: &[NodeId],
        span: &Span,
    ) -> Result<usize, LowerError> {
        let mismatch = || LowerError::Mismatch {
            builtin: builtin.name.clone(),
            widths: children.iter().map(|&c| self.nodes[c].width).collect(),
            span: span.clone(),
        };
        let types: Vec<Type> = children
            .iter()
            .map(|&c| match self.nodes[c].op {
                Op::Handle(i) => Type::named(self.shared.tracks[i].ty()),
                _ => Type::num(self.nodes[c].width as u32),
            })
            .collect();
        // Declared types were checked already; a computed rule is asked again for the widths.
        let result = match builtin.constant.typing {
            None => builtin.constant.result.clone(),
            Some(_) => builtin.result_type(&types).map_err(|_| mismatch())?,
        };
        match result {
            Type::Num(Width::Literal(w)) => Ok(w as usize),
            Type::Nat | Type::Bool => Ok(1),
            _ => Err(mismatch()),
        }
    }

    /// A constant's `track` realisation applied to numbers and whole-track values: a
    /// whole-track value computed once per edit.
    fn lower_track(
        &mut self,
        constant: Arc<Builtin>,
        arguments: &[Value],
        span: &Span,
    ) -> Result<NodeId, LowerError> {
        let mut track_arguments = Vec::new();
        for argument in arguments {
            let node = self.lower(argument, span)?;
            self.plug_knobs(&constant, &[node]);
            track_arguments.push(match &self.nodes[node].op {
                Op::Handle(i) => TrackArgument::Track(*i),
                Op::Constant(x) => TrackArgument::Number(vec![*x]),
                // Read at its boxed value: a change recompiles and re-tabulates.
                Op::Knob { value, .. } => TrackArgument::Number(vec![*value]),
                _ => {
                    let what = format!("{} of a value that changes per frame", constant.name);
                    return Err(LowerError::NotAValue {
                        term: what,
                        span: span.clone(),
                    });
                }
            });
        }
        let ty: Arc<str> = match &constant.constant.result {
            Type::Named { name, .. } => name.as_str().into(),
            _ => constant.name.as_str().into(),
        };
        let source = TrackSource::Apply {
            constant,
            arguments: track_arguments,
            ty,
        };
        Ok(self.track_node(source, span))
    }

    /// The node of a knob, one per place; it lives in the frame stage.
    fn knob_node(
        &mut self,
        value: f32,
        whole: bool,
        place: Span,
        overrides: nagelfluh_module::Control,
        span: &Span,
    ) -> NodeId {
        let knobs = &mut self.shared.knobs;
        let index = match knobs
            .iter()
            .position(|k| k.span == place && place.is_some())
        {
            Some(index) => index,
            None => {
                let control = overrides.clone();
                knobs.push(KnobEntry {
                    span: place,
                    value,
                    whole,
                    control,
                    overrides,
                });
                knobs.len() - 1
            }
        };
        self.push(Op::Knob { index, value }, vec![], 1, Stage::Frame, span)
    }

    /// Gives each knob among `children` the control of the parameter it is plugged into, the
    /// marker's overrides over it, the first time it is plugged in.
    fn plug_knobs(&mut self, builtin: &Builtin, children: &[NodeId]) {
        let offset = builtin.arity().saturating_sub(children.len());
        for (i, &child) in children.iter().enumerate() {
            if let Some(parameter) = builtin.constant.parameters.get(offset + i) {
                self.plug_knob(child, &parameter.control);
            }
        }
    }

    /// Gives the knob at `node`, if it is one, the control `control` with its overrides over it,
    /// the first time it is plugged in.
    fn plug_knob(&mut self, node: NodeId, control: &nagelfluh_module::Control) {
        let Op::Knob { index, .. } = self.nodes[node].op else {
            return;
        };
        let knob = &mut self.shared.knobs[index];
        if knob.control == knob.overrides {
            knob.control = crate::knob::merged(control, &knob.overrides);
        }
    }

    /// The node of a whole-track value, the same source once.
    fn track_node(&mut self, source: TrackSource, span: &Span) -> NodeId {
        let tracks = &mut self.shared.tracks;
        let same = |a: &TrackSource, b: &TrackSource| match (a, b) {
            (TrackSource::Given { name: x, .. }, TrackSource::Given { name: y, .. }) => x == y,
            (
                TrackSource::Apply {
                    constant: c,
                    arguments: a,
                    ..
                },
                TrackSource::Apply {
                    constant: d,
                    arguments: b,
                    ..
                },
            ) => c.name == d.name && a == b,
            _ => false,
        };
        let index = match tracks.iter().position(|t| same(t, &source)) {
            Some(index) => index,
            None => {
                tracks.push(source);
                tracks.len() - 1
            }
        };
        self.push(Op::Handle(index), vec![], 0, Stage::Track, span)
    }

    /// A projection that reduction left stuck: of a value whose components are not a tuple.
    fn lower_projection(
        &mut self,
        tuple: &Value,
        index: &Value,
        span: &Span,
    ) -> Result<NodeId, LowerError> {
        let head = self.lower(tuple, span)?;
        let width = self.nodes[head].width;
        let number = match index.view() {
            View::Number(x) => Some(x),
            _ => None,
        };
        let component = number.filter(|i| i.fract() == 0.0 && *i >= 0.0 && (*i as usize) < width);
        let Some(component) = component else {
            return Err(LowerError::Index {
                index: index.describe(),
                width,
                span: span.clone(),
            });
        };
        Ok(self.component(head, component as usize, span))
    }

    fn component(&mut self, of: NodeId, index: usize, span: &Span) -> NodeId {
        if self.nodes[of].width == 1 {
            return of;
        }
        let stage = self.nodes[of].stage;
        self.push(Op::Component(index), vec![of], 1, stage, span)
    }

    /// One scalar node per component of `id`.
    fn scalars(&mut self, id: NodeId, span: &Span) -> Vec<NodeId> {
        let node = &self.nodes[id];
        match node.op {
            Op::Tuple => node
                .children
                .clone()
                .into_iter()
                .flat_map(|c| self.scalars(c, span))
                .collect(),
            _ => (0..node.width)
                .map(|i| self.component(id, i, span))
                .collect(),
        }
    }

    /// `iterate n f z` with a count that is not a number: a loop whose state is one given per
    /// component of `z`. The body is `f` applied to the tuple of those givens.
    fn lower_loop(
        &mut self,
        count: &Value,
        function: &Value,
        init: &Value,
        span: &Span,
    ) -> Result<NodeId, LowerError> {
        if self.mode == Mode::Signal {
            return Err(LowerError::Given {
                name: "iterate with a count that is not a number".into(),
                span: span.clone(),
            });
        }
        let count = self.lower(count, span)?;
        if self.nodes[count].width != 1 {
            let widths = vec![self.nodes[count].width];
            return Err(LowerError::Mismatch {
                builtin: "iterate".into(),
                widths,
                span: span.clone(),
            });
        }
        let init_value = init.clone();
        let init = self.lower(init, span)?;
        let width = self.nodes[init].width;
        let init = self.scalars(init, span);
        let made = self
            .loops_made
            .iter()
            .find(|(c, i, f, _)| *c == count && *i == init && *f == function.id());
        if let Some(&(_, _, _, iterate)) = made {
            return Ok(iterate);
        }

        let loop_index = self.loops.len();
        self.loops.push(Loop::default());
        let givens: Vec<Value> = (0..width)
            .map(|component| {
                Value::given(
                    Role::LoopState {
                        loop_index,
                        component,
                    },
                    span.clone(),
                )
            })
            .collect();
        let state = self.lower_all(&givens, span)?;
        let state_value = self.mirror(&init_value, &mut givens.into_iter(), span)?;
        let body = function.apply(&state_value);
        let next = self.lower(&body, span)?;
        if self.nodes[next].width != width {
            let to = self.nodes[next].width;
            return Err(LowerError::LoopWidth {
                from: width,
                to,
                span: span.clone(),
            });
        }
        let next = self.scalars(next, span);
        self.loops[loop_index] = Loop { state, next };

        let children = std::iter::once(count).chain(init.iter().copied()).collect();
        let iterate = self.push(Op::Iterate(loop_index), children, width, Stage::Pixel, span);
        self.loops_made.push((count, init, function.id(), iterate));
        self.alive.push(function.clone());
        Ok(iterate)
    }

    /// A field of a record that is a loop's final state: its components, found from the layout
    /// of the loop's initial state.
    fn lower_field(
        &mut self,
        record: &Value,
        label: &str,
        span: &Span,
    ) -> Result<NodeId, LowerError> {
        let missing = || LowerError::NotAValue {
            term: format!("field {label}"),
            span: span.clone(),
        };
        let View::Neutral(Neutral::Iterate { init, .. }) = record.view() else {
            return Err(missing());
        };
        let atoms = match init.view() {
            View::Tuple(elements) => elements,
            _ => vec![init.clone()],
        };
        let mut offset = 0;
        let mut found = None;
        for atom in &atoms {
            let node = self.lower(atom, span)?;
            let width = self.nodes[node].width;
            if atom.label().as_deref() == Some(label) {
                found = Some((offset, width));
            }
            offset += width;
        }
        let (start, width) = found.ok_or_else(missing)?;
        let whole = self.lower(record, span)?;
        let components: Vec<NodeId> = (start..start + width)
            .map(|i| self.component(whole, i, span))
            .collect();
        match components.as_slice() {
            [one] => Ok(*one),
            _ => {
                let stage = self.stage_of(&components);
                Ok(self.push(Op::Tuple, components, width, stage, span))
            }
        }
    }

    /// A value of the same shape as `like` (its tuples, boxes and labels), whose numbers are
    /// taken from `givens` in order: the state of a loop as its body sees it.
    fn mirror(
        &mut self,
        like: &Value,
        givens: &mut impl Iterator<Item = Value>,
        span: &Span,
    ) -> Result<Value, LowerError> {
        match like.view() {
            View::Tuple(elements) => {
                let elements = elements
                    .iter()
                    .map(|e| self.mirror(e, givens, span))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Value::tuple(elements))
            }
            View::Boxed(contents) => Ok(like.rebox(self.mirror(&contents, givens, span)?)),
            _ => {
                let node = self.lower(like, span)?;
                let width = self.nodes[node].width;
                let taken: Vec<Value> = givens.take(width).collect();
                Ok(match width {
                    1 => taken[0].clone(),
                    _ => Value::tuple(taken),
                })
            }
        }
    }

    /// The child of a sample or a filter read: a time that does not depend on `p`.
    fn lower_time(&mut self, time: &Value, what: &str, span: &Span) -> Result<NodeId, LowerError> {
        let time = self.lower(time, span)?;
        if self.nodes[time].stage == Stage::Pixel || self.nodes[time].width != 1 {
            return Err(LowerError::TimeOfPosition {
                what: what.into(),
                span: span.clone(),
            });
        }
        Ok(time)
    }

    fn lower_sample(
        &mut self,
        feature: std::sync::Arc<str>,
        time: &Value,
        span: &Span,
    ) -> Result<NodeId, LowerError> {
        let time = self.lower_time(time, &feature, span)?;
        let stage = self.nodes[time].stage.max(Stage::Track);
        Ok(self.push(Op::Sample(feature), vec![time], 1, stage, span))
    }

    /// A filter read: its signal becomes a program of the signal time, tabulated per track by
    /// the filter's `track` realisation; its other parameters must be numbers.
    fn lower_filtered(
        &mut self,
        filter: Arc<Builtin>,
        children: &[Value],
        span: &Span,
    ) -> Result<NodeId, LowerError> {
        let Some(signal_at) = Filtered::signal_at(&filter) else {
            return Err(LowerError::NotAValue {
                term: format!("{} without a signal", filter.name),
                span: span.clone(),
            });
        };
        let (time, arguments) = children
            .split_last()
            .expect("a filter is applied to its time");
        let mut parameters = Vec::new();
        let declared = filter.constant.parameters.iter();
        for (index, (declared, value)) in declared.zip(arguments).enumerate() {
            if index == signal_at {
                continue;
            }
            let x = match value.view() {
                View::Number(x) => Some(x),
                // Read at its boxed value: a change re-tabulates.
                View::Neutral(Neutral::Knob {
                    value,
                    whole,
                    span: place,
                    overrides,
                }) => {
                    let node = self.knob_node(value, whole, place, overrides, span);
                    self.plug_knob(node, &declared.control);
                    Some(value)
                }
                _ => None,
            };
            let Some(x) = x else {
                return Err(LowerError::Parameter {
                    filter: filter.name.clone(),
                    parameter: declared.name.clone(),
                    term: value.describe(),
                    span: span.clone(),
                });
            };
            parameters.push(x);
        }
        let program = self.lower_signal(&filter.name, &arguments[signal_at], span)?;
        let signal = Signal {
            filter: filter.clone(),
            parameters,
            signal_at,
            program,
        };
        let index = match self
            .shared
            .signals
            .iter()
            .position(|s| same_signal(s, &signal))
        {
            Some(index) => index,
            None => {
                self.shared.signals.push(signal);
                self.shared.signals.len() - 1
            }
        };
        let time = self.lower_time(time, &filter.name, span)?;
        let stage = self.nodes[time].stage.max(Stage::Track);
        Ok(self.push(Op::Filtered(index), vec![time], 1, stage, span))
    }

    fn lower_signal(
        &mut self,
        filter: &str,
        signal: &Value,
        span: &Span,
    ) -> Result<Program, LowerError> {
        let time = Value::given(Role::SignalTime, span.clone());
        let applied = signal.apply(&time);
        let mut lowering = Lowering::new(Mode::Signal, self.shared);
        let result = lowering.lower(&applied, span)?;
        let width = lowering.nodes[result].width;
        if width != 1 {
            return Err(LowerError::Mismatch {
                builtin: filter.into(),
                widths: vec![width],
                span: span.clone(),
            });
        }
        Ok(lowering.finish(result))
    }
}

/// Two signals are the same when their filters, parameters and programs are.
fn same_signal(a: &Signal, b: &Signal) -> bool {
    let same_node = |x: &Node, y: &Node| key(&x.op) == key(&y.op) && x.children == y.children;
    a.filter.name == b.filter.name
        && a.signal_at == b.signal_at
        && a.parameters == b.parameters
        && a.program.result == b.program.result
        && a.program.nodes.len() == b.program.nodes.len()
        && a.program
            .nodes
            .iter()
            .zip(&b.program.nodes)
            .all(|(x, y)| same_node(x, y))
}
