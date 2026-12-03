//! From a term to the residual program: reduction to normal form, fused with hash-consing,
//! typing and staging. Substitution copies terms, so the walk remembers every term it has seen
//! by address and every node it has built by structure: a shared subterm becomes one node.
//! Over 300 lines: one walk over the symbols lowering knows, each a short function.

use std::{collections::HashMap, ops::Range, sync::Arc};

use super::{Loop, LowerError, Node, NodeId, Op, Program, Residual, Signal, Stage};
use crate::{
    builtin::{Prim, number},
    given::{Given, Role},
    iterate::Iterate,
    kernel::{Apply, Hint, Lam, Project, Term, Tup},
    signal::{Filtered, Sample},
};

type Span = Option<Range<usize>>;

/// The program of a distance: a term whose value has one component.
pub fn lower_scene(term: &Term) -> Result<Residual, LowerError> {
    let residual = lower_value(term)?;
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
pub fn lower_value(term: &Term) -> Result<Residual, LowerError> {
    let mut signals = Vec::new();
    let mut lowering = Lowering::new(Mode::Scene, &mut signals);
    let result = lowering.lower(term, &None)?;
    let program = lowering.finish(result);
    Ok(Residual { program, signals })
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
    Builtin(usize),
    Tuple,
    Component(usize),
    Iterate(usize),
    Sample(Arc<str>),
    Filtered(usize),
}

fn key(op: &Op) -> Key {
    match op {
        Op::Constant(x) => Key::Constant(x.to_bits()),
        Op::Given(role) => Key::Given(*role),
        Op::Builtin(b) => Key::Builtin(*b as *const _ as usize),
        Op::Tuple => Key::Tuple,
        Op::Component(i) => Key::Component(*i),
        Op::Iterate(i) => Key::Iterate(*i),
        Op::Sample(name) => Key::Sample(name.clone()),
        Op::Filtered(i) => Key::Filtered(*i),
    }
}

struct Lowering<'s> {
    mode: Mode,
    nodes: Vec<Node>,
    loops: Vec<Loop>,
    by_address: HashMap<usize, NodeId>,
    by_structure: HashMap<(Key, Vec<NodeId>), NodeId>,
    /// Every term remembered by address, kept alive so no address is reused.
    alive: Vec<Term>,
    /// Each loop by what makes it: count, initial state, function, and its iterate node. A
    /// substituted copy of a stuck iterate finds its loop here.
    loops_made: Vec<(NodeId, Vec<NodeId>, Term, NodeId)>,
    signals: &'s mut Vec<Signal>,
}

impl<'s> Lowering<'s> {
    fn new(mode: Mode, signals: &'s mut Vec<Signal>) -> Self {
        Lowering {
            mode,
            nodes: Vec::new(),
            loops: Vec::new(),
            by_address: HashMap::new(),
            by_structure: HashMap::new(),
            alive: Vec::new(),
            loops_made: Vec::new(),
            signals,
        }
    }

    fn finish(self, result: NodeId) -> Program {
        Program {
            nodes: self.nodes,
            result,
            loops: self.loops,
        }
    }

    /// The node of a term's normal form. `span` is where the nearest enclosing written node is.
    fn lower(&mut self, term: &Term, span: &Span) -> Result<NodeId, LowerError> {
        if let Some(&id) = self.by_address.get(&term.address()) {
            return Ok(id);
        }
        let head = term.clone().whnf();
        let id = match self.by_address.get(&head.address()) {
            Some(&id) => id,
            None => {
                let span = hint(&head)
                    .and_then(|h| h.span.clone())
                    .or_else(|| span.clone());
                self.lower_head(&head, &span)?
            }
        };
        for term in [term.clone(), head] {
            self.by_address.insert(term.address(), id);
            self.alive.push(term);
        }
        Ok(id)
    }

    /// The node of a term in weak head normal form.
    fn lower_head(&mut self, term: &Term, span: &Span) -> Result<NodeId, LowerError> {
        if let Some(x) = number(term) {
            return Ok(self.push(Op::Constant(x), vec![], 1, Stage::Constant, span));
        }
        if let Some((given, ())) = term.get::<Given>() {
            return self.lower_given(given.role, &term.to_string(), span);
        }
        if let Some((_, elements)) = term.get::<Tup>() {
            return self.lower_tuple(elements, span);
        }
        if let Some((prim, arguments)) = term.get::<Prim>() {
            return self.lower_prim(prim, arguments, span);
        }
        if let Some((_, (tuple, [index]))) = term.get::<Project>() {
            return self.lower_projection(tuple, index, span);
        }
        if let Some((_, children)) = term.get::<Iterate>() {
            return self.lower_loop(children, span);
        }
        if let Some((sample, time)) = term.get::<Sample>() {
            return self.lower_sample(sample, time, span);
        }
        if let Some((filtered, children)) = term.get::<Filtered>() {
            return self.lower_filtered(filtered, children, span);
        }
        Err(not_a_value(term, span))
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

    fn lower_all(&mut self, terms: &[Term], span: &Span) -> Result<Vec<NodeId>, LowerError> {
        terms.iter().map(|t| self.lower(t, span)).collect()
    }

    fn lower_given(&mut self, role: Role, name: &str, span: &Span) -> Result<NodeId, LowerError> {
        let stage = match (self.mode, role) {
            (Mode::Scene, Role::Position(_)) => Stage::Pixel,
            (Mode::Scene, Role::Time) => Stage::Frame,
            (Mode::Signal, Role::SignalTime) => Stage::Track,
            (_, Role::LoopState { .. }) => Stage::Pixel,
            _ => {
                return Err(LowerError::Given {
                    name: name.into(),
                    span: span.clone(),
                });
            }
        };
        Ok(self.push(Op::Given(role), vec![], 1, stage, span))
    }

    fn lower_tuple(&mut self, elements: &[Term], span: &Span) -> Result<NodeId, LowerError> {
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
        prim: &Prim,
        arguments: &[Term],
        span: &Span,
    ) -> Result<NodeId, LowerError> {
        let children = self.lower_all(arguments, span)?;
        let widths: Vec<usize> = children.iter().map(|&c| self.nodes[c].width).collect();
        let builtin = prim.builtin;
        let width = builtin
            .result_width(&widths)
            .map_err(|m| LowerError::Mismatch {
                builtin: builtin.name,
                widths: m.widths,
                span: span.clone(),
            })?;
        let stage = self.stage_of(&children);
        Ok(self.push(Op::Builtin(builtin), children, width, stage, span))
    }

    /// A projection that reduction left stuck: of a value whose components are not a tuple.
    fn lower_projection(
        &mut self,
        tuple: &Term,
        index: &Term,
        span: &Span,
    ) -> Result<NodeId, LowerError> {
        let index = index.clone().whnf();
        let head = self.lower(tuple, span)?;
        let width = self.nodes[head].width;
        let component =
            number(&index).filter(|i| i.fract() == 0.0 && *i >= 0.0 && (*i as usize) < width);
        let Some(component) = component else {
            return Err(LowerError::Index {
                index: index.to_string(),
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
        [count, function, init]: &[Term; 3],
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
                builtin: "iterate",
                widths,
                span: span.clone(),
            });
        }
        let init = self.lower(init, span)?;
        let width = self.nodes[init].width;
        let init = self.scalars(init, span);
        let made = self
            .loops_made
            .iter()
            .find(|(c, i, f, _)| *c == count && *i == init && f == function);
        if let Some(&(_, _, _, iterate)) = made {
            return Ok(iterate);
        }

        let loop_index = self.loops.len();
        self.loops.push(Loop::default());
        let hint = Hint {
            name: None,
            span: span.clone(),
        };
        let givens: Vec<Term> = (0..width)
            .map(|component| {
                Given::term(
                    Role::LoopState {
                        loop_index,
                        component,
                    },
                    hint.clone(),
                )
            })
            .collect();
        let state = self.lower_all(&givens, span)?;
        let state_term = if width == 1 {
            givens[0].clone()
        } else {
            Term::new(Tup, givens)
        };
        let body = Term::new(Apply::default(), (function.clone(), [state_term]));
        let next = self.lower(&body, span)?;
        if self.nodes[next].width != width {
            return Err(LowerError::LoopWidth {
                from: width,
                to: self.nodes[next].width,
                span: span.clone(),
            });
        }
        let next = self.scalars(next, span);
        self.loops[loop_index] = Loop { state, next };

        let children = std::iter::once(count).chain(init.iter().copied()).collect();
        let iterate = self.push(Op::Iterate(loop_index), children, width, Stage::Pixel, span);
        self.loops_made
            .push((count, init, function.clone(), iterate));
        Ok(iterate)
    }

    /// The child of a sample or a filter read: a time that does not depend on `p`.
    fn lower_time(&mut self, time: &Term, what: &str, span: &Span) -> Result<NodeId, LowerError> {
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
        sample: &Sample,
        time: &Term,
        span: &Span,
    ) -> Result<NodeId, LowerError> {
        let time = self.lower_time(time, &sample.feature, span)?;
        let stage = self.nodes[time].stage.max(Stage::Track);
        Ok(self.push(
            Op::Sample(sample.feature.clone()),
            vec![time],
            1,
            stage,
            span,
        ))
    }

    /// A filter read: its signal becomes a program of the signal time, tabulated per track.
    fn lower_filtered(
        &mut self,
        filtered: &Filtered,
        children: &[Term],
        span: &Span,
    ) -> Result<NodeId, LowerError> {
        let filter = filtered.filter;
        let names = filter.parameters();
        let parameters = names
            .iter()
            .zip(children)
            .map(|(&parameter, term)| {
                let term = term.clone().reduce();
                number(&term).ok_or_else(|| LowerError::Parameter {
                    filter: filter.name(),
                    parameter,
                    term: term.to_string(),
                    span: span.clone(),
                })
            })
            .collect::<Result<Vec<f32>, _>>()?;
        let (signal, time) = (&children[names.len()], &children[names.len() + 1]);

        let program = self.lower_signal(filter.name(), signal, span)?;
        let signal = Signal {
            filter,
            parameters,
            program,
        };
        let index = match self.signals.iter().position(|s| same_signal(s, &signal)) {
            Some(index) => index,
            None => {
                self.signals.push(signal);
                self.signals.len() - 1
            }
        };
        let time = self.lower_time(time, filter.name(), span)?;
        let stage = self.nodes[time].stage.max(Stage::Track);
        Ok(self.push(Op::Filtered(index), vec![time], 1, stage, span))
    }

    fn lower_signal(
        &mut self,
        filter: &'static str,
        signal: &Term,
        span: &Span,
    ) -> Result<Program, LowerError> {
        let time = Given::term(
            Role::SignalTime,
            Hint {
                name: None,
                span: span.clone(),
            },
        );
        let applied = Term::new(Apply::default(), (signal.clone(), [time]));
        let mut lowering = Lowering::new(Mode::Signal, self.signals);
        let result = lowering.lower(&applied, span)?;
        let width = lowering.nodes[result].width;
        if width != 1 {
            return Err(LowerError::Mismatch {
                builtin: filter,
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
    std::ptr::addr_eq(a.filter, b.filter)
        && a.parameters == b.parameters
        && a.program.result == b.program.result
        && a.program.nodes.len() == b.program.nodes.len()
        && a.program
            .nodes
            .iter()
            .zip(&b.program.nodes)
            .all(|(x, y)| same_node(x, y))
}

/// The hint of a node written in the source, for the symbols that carry one.
fn hint(term: &Term) -> Option<&Hint> {
    None.or_else(|| term.get::<Lam>().map(|(l, _)| &l.0))
        .or_else(|| term.get::<Prim>().map(|(p, _)| &p.hint))
        .or_else(|| term.get::<Iterate>().map(|(i, _)| &i.0))
        .or_else(|| term.get::<Given>().map(|(g, _)| &g.hint))
        .or_else(|| term.get::<Sample>().map(|(s, _)| &s.hint))
        .or_else(|| term.get::<Filtered>().map(|(f, _)| &f.hint))
}

/// The error for a term in weak head normal form that has no node.
fn not_a_value(term: &Term, span: &Span) -> LowerError {
    let span = span.clone();
    if let Some((lam, _)) = term.get::<Lam>() {
        let name = lam.0.name.as_deref().unwrap_or("λ").to_string();
        return LowerError::Function { name, span };
    }
    if let Some((_, (head, _))) = term.get::<Apply>() {
        return LowerError::NotAFunction {
            head: head.to_string(),
            span,
        };
    }
    LowerError::NotAValue {
        term: term.to_string(),
        span,
    }
}
