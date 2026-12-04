//! The program as the node editor sees it: plain data built from the checked program. Every
//! definition (and the result) is a node keyed by its name, stable across edits that do not
//! rename it. A definition whose value is one application of a declared constant (an analysis
//! operator, a reader, a filter, `clamp`, a host's function) has the constant's parameters as
//! rows; any other value (`+ - * /`, a tuple, a mixture) is one node showing its text, with a row per
//! definition it reads and per knob in it. A definition whose value is a function has an inner
//! graph with its parameters as boundaries. Knows the kernel's terms and the checker; nothing of
//! a UI. Over 300 lines: one projection of a program, its rows, feeds and text, which share the
//! scope of names.

use std::{ops::Range, sync::Arc};

use nagelfluh_module::{ColourRole, Control};

use crate::{
    builtin::{Builtin, Prim},
    given::{Given, Role},
    kernel::{
        Ann, Apply, Checker, Float, Hint, Int, Lam, LamOf, Param, Pi, Poly, Term, Tup, TypeError,
    },
    knob::Knob,
    signal::Filtered,
};

/// The key of the program's result.
pub const RESULT: &str = "result";

/// A graph of nodes: the program's, or a function definition's inside.
#[derive(Clone, Debug, Default)]
pub struct EditorGraph {
    pub nodes: Vec<EditorNode>,
    pub wires: Vec<EditorWire>,
    /// Keys of the nodes whose values leave this graph: the program's result, a function's.
    pub outputs: Vec<String>,
    /// Inside a function: its parameters, by name and type.
    pub parameters: Vec<(String, String)>,
}

#[derive(Clone, Debug)]
pub struct EditorNode {
    /// The definition's name, or `RESULT`.
    pub key: String,
    pub title: String,
    /// The declared constant the value applies, if it is one application of one.
    pub callee: Option<String>,
    pub inputs: Vec<InputRow>,
    /// The value's type, short.
    pub ty: String,
    pub kind: NodeKind,
    /// What the node can show while the scene runs.
    pub live: Live,
    /// The value's text, for a node that is not one call.
    pub text: Option<String>,
    /// A function definition's inside.
    pub inner: Option<EditorGraph>,
    /// The definition's name in the source.
    pub span: Option<Range<usize>>,
    /// The program up to this definition, returning it: a closed term a host can lower to show
    /// the value live.
    pub probe: Option<Term>,
}

/// One input row: a parameter of the callee, or a definition or knob an expression reads.
#[derive(Clone, Debug)]
pub struct InputRow {
    pub name: String,
    pub ty: String,
    pub control: Control,
    pub feed: Feed,
    /// The position of the call's argument this row shows; none for a row an expression reads.
    pub argument: Option<usize>,
}

/// What feeds a row.
#[derive(Clone, Debug, PartialEq)]
pub enum Feed {
    /// Another node's result, by key.
    Node(String),
    /// The enclosing function's parameter `i`.
    Parameter(usize),
    /// A knob: its value and the span of its literal.
    Knob {
        value: f32,
        span: Option<Range<usize>>,
    },
    /// A literal, as written.
    Literal(String),
    /// A larger expression, as text.
    Expression(String),
    /// A hole: nothing connected yet; the row's type says what it needs.
    Missing,
}

/// What a node makes, for its colour.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NodeKind {
    /// Depends on the position: a field of the scene.
    Field,
    /// A number per frame.
    Number,
    /// A function of time, or a whole-track curve.
    Signal,
    /// Another whole-track value (sound, spectra, events).
    Track,
    Record,
    Function,
}

/// What a node can show live.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Live {
    /// A value per frame.
    Frame,
    /// A whole-track curve, drawn as a sparkline.
    Curve,
    Nothing,
}

/// A wire from `from`'s result to row `input` of `to`.
#[derive(Clone, Debug, PartialEq)]
pub struct EditorWire {
    pub from: String,
    pub to: String,
    pub input: usize,
}

/// The colour role a module declared for a base type, by the type's name.
pub type TypeRoles<'a> = &'a dyn Fn(&str) -> ColourRole;

/// The editor's graph of a parsed program, checked with `checker` (whose `add` adds widths);
/// `roles` gives the declared colour role of the modules' base types.
pub fn graph(
    term: &Term,
    checker: &mut Checker,
    roles: TypeRoles,
) -> Result<EditorGraph, TypeError> {
    let mut graph = EditorGraph::default();
    let mut scope = Vec::new();
    let mut chain = Vec::new();
    walk(term, &mut scope, &mut chain, checker, roles, &mut graph)?;
    Ok(graph)
}

/// A name in scope: a definition (with whether it depends on the position) or a function's
/// parameter.
#[derive(Clone)]
enum Bound {
    /// A definition; a function definition with its parameters' names and types.
    Definition {
        name: String,
        pixel: bool,
        parameters: Vec<(String, String)>,
    },
    Parameter {
        index: usize,
        name: String,
    },
}

/// The definitions so far, to build probes: name hint, value.
type Chain = Vec<(Hint, Term)>;

fn walk(
    term: &Term,
    scope: &mut Vec<Bound>,
    chain: &mut Chain,
    cx: &mut Checker,
    roles: TypeRoles,
    graph: &mut EditorGraph,
) -> Result<(), TypeError> {
    if let Some((lam, body, value)) = definition(term) {
        let name = lam.name.as_deref().unwrap_or("_").to_owned();
        let ty = cx.infer(&value)?;
        let node = node(
            &name,
            &unannotated(&value),
            &ty,
            lam.span.clone(),
            scope,
            chain,
            cx,
            roles,
        );
        let pixel = node.kind == NodeKind::Field;
        let parameters = node
            .inner
            .as_ref()
            .map_or_else(Vec::new, |inner| inner.parameters.clone());
        graph.nodes.push(node);
        scope.push(Bound::Definition {
            name,
            pixel,
            parameters,
        });
        chain.push((lam.clone(), value.clone()));
        let evaluated = cx.evaluate(&value);
        let body = body.clone();
        let result = cx.under(ty, Some(evaluated), |cx, _| {
            crate::kernel::deep(|| walk(&body, scope, chain, cx, roles, graph))
        });
        scope.pop();
        chain.pop();
        return result;
    }
    // A hole as the whole result is the distance not connected yet.
    let ty = match term.get::<crate::hole::Hole>() {
        Some(_) => {
            cx.check(term, &crate::kernel::num_type(1))?;
            crate::kernel::num_type(1)
        }
        None => cx.infer(term)?,
    };
    let mut result = node(RESULT, term, &ty, term.span(), scope, chain, cx, roles);
    result.probe = None;
    graph.nodes.push(result);
    graph.outputs.push(RESULT.into());
    wire_up(graph);
    Ok(())
}

/// `(x => body) value`: a definition, with its value as written (with a stated type, if any).
fn definition(term: &Term) -> Option<(Hint, Term, Term)> {
    let (_, (head, [value])) = term.get::<Apply>()?;
    let (Lam(hint), body) = head.get::<Lam>()?;
    Some((hint.clone(), body.clone(), value.clone()))
}

/// A value without its stated type.
fn unannotated(value: &Term) -> Term {
    value
        .get::<Ann>()
        .map_or(value.clone(), |(_, (inner, _))| inner.clone())
}

/// The node of a definition or the result.
// What a node needs of its surroundings is these eight; a struct for them would be built once here.
#[allow(clippy::too_many_arguments)]
fn node(
    key: &str,
    value: &Term,
    ty: &Term,
    span: Option<Range<usize>>,
    scope: &[Bound],
    chain: &Chain,
    cx: &Checker,
    roles: TypeRoles,
) -> EditorNode {
    let shown = cx.show(ty);
    let kind = kind_of(ty, value, scope, roles);
    let named = ty.get::<crate::module_types::NamedType>().is_some();
    let live = match kind {
        NodeKind::Number => Live::Frame,
        // A track value of a type declared as a signal can be sampled over the whole track.
        NodeKind::Signal if named => Live::Curve,
        _ => Live::Nothing,
    };
    let (callee, inputs, text) = match call(value) {
        Some((builtin, arguments)) if !is_arithmetic(&builtin) => {
            let rows = builtin
                .constant
                .parameters
                .iter()
                .zip(&arguments)
                .enumerate()
                .map(|(index, (parameter, argument))| InputRow {
                    name: parameter.name.clone(),
                    ty: short(&parameter.ty),
                    control: parameter.control.clone(),
                    feed: feed(argument, scope),
                    argument: Some(index),
                })
                .collect();
            (Some(builtin.name.clone()), rows, None)
        }
        _ => match applied_definition(value, scope) {
            Some((function, rows)) => (Some(function), rows, None),
            None => (None, reads(value, scope), Some(text(value, &names(scope)))),
        },
    };
    let inner = function_inside(value, ty, scope, cx);
    let probe = (!chain.is_empty() || key != RESULT).then(|| probe(chain, key, value));
    EditorNode {
        key: key.into(),
        title: callee.clone().map_or(key.into(), |c| {
            if key == RESULT {
                c
            } else {
                format!("{key}: {c}")
            }
        }),
        callee,
        inputs,
        ty: shown,
        kind: if inner.is_some() {
            NodeKind::Function
        } else {
            kind
        },
        live: if inner.is_some() { Live::Nothing } else { live },
        text,
        inner,
        span,
        probe,
    }
}

/// The program up to the definition `key` (whose value is `value`), returning it.
fn probe(chain: &Chain, key: &str, value: &Term) -> Term {
    let hint = Hint {
        name: Some(key.into()),
        span: None,
    };
    let body = Term::new(Lam(hint), Term::new(Param(0), ()));
    let returning = Term::new(Apply::default(), (body, [value.clone()]));
    chain.iter().rev().fold(returning, |body, (hint, value)| {
        Term::new(
            Apply::default(),
            (Term::new(Lam(hint.clone()), body), [value.clone()]),
        )
    })
}

/// An application of a function definition to all its arguments: the definition's name, and a
/// row for the definition itself followed by one per parameter.
fn applied_definition(value: &Term, scope: &[Bound]) -> Option<(String, Vec<InputRow>)> {
    let mut arguments = Vec::new();
    let mut head = value.clone();
    while let Some((inner, argument)) = head
        .get::<Apply>()
        .map(|(_, (h, [x]))| (h.clone(), x.clone()))
    {
        arguments.insert(0, argument);
        head = inner;
    }
    let (Param(k), ()) = head.get::<Param>()?;
    let Some(Bound::Definition {
        name, parameters, ..
    }) = bound(scope, *k)
    else {
        return None;
    };
    if parameters.is_empty() || parameters.len() != arguments.len() {
        return None;
    }
    let function = InputRow {
        name: name.clone(),
        ty: String::new(),
        control: Control::default(),
        feed: Feed::Node(name.clone()),
        argument: None,
    };
    let rows = parameters.iter().zip(&arguments).enumerate().map(
        |(index, ((parameter, ty), argument))| InputRow {
            name: parameter.clone(),
            ty: ty.clone(),
            control: Control::default(),
            feed: feed(argument, scope),
            argument: Some(index),
        },
    );
    Some((
        name.clone(),
        std::iter::once(function).chain(rows).collect(),
    ))
}

/// The constant a value applies with all its arguments, if it is one application of one.
fn call(value: &Term) -> Option<(Arc<Builtin>, Vec<Term>)> {
    let mut arguments = Vec::new();
    let mut head = value.clone();
    while let Some((_, (inner, [argument]))) = head
        .get::<Apply>()
        .map(|(a, (h, [x]))| (a.clone(), (h.clone(), [x.clone()])))
    {
        arguments.insert(0, argument);
        head = inner;
    }
    let builtin = constant_of(&head)?;
    (arguments.len() == builtin.constant.parameters.len()
        || Filtered::signal_at(&builtin).is_some()
            && arguments.len() + 1 >= builtin.constant.parameters.len())
    .then_some((builtin, arguments))
}

/// The module constant a term stands for: λs (typed or not) around its node.
fn constant_of(term: &Term) -> Option<Arc<Builtin>> {
    if let Some((_, function)) = term.get::<Poly>() {
        return constant_of(function);
    }
    if let Some((_, (_, lam))) = term.get::<LamOf>() {
        return constant_of(lam);
    }
    if let Some((_, body)) = term.get::<Lam>() {
        return constant_of(body);
    }
    if let Some((prim, _)) = term.get::<Prim>() {
        return Some(prim.builtin.clone());
    }
    term.get::<Filtered>().map(|(f, _)| f.filter.clone())
}

/// Plain arithmetic: an operator the source writes as a symbol (`+`, `-`, `*`, `/`), which
/// folds into its node's text. Every other constant applied in full gets rows.
fn is_arithmetic(builtin: &Builtin) -> bool {
    INFIX.iter().any(|(name, _)| *name == builtin.name)
}

/// What feeds an argument row.
fn feed(argument: &Term, scope: &[Bound]) -> Feed {
    if let Some((Param(k), ())) = argument.get::<Param>() {
        return match bound(scope, *k) {
            Some(Bound::Definition { name, .. }) => Feed::Node(name.clone()),
            Some(Bound::Parameter { index, .. }) => Feed::Parameter(*index),
            None => Feed::Expression(argument.to_string()),
        };
    }
    if let Some((knob, ())) = argument.get::<Knob>() {
        return Feed::Knob {
            value: knob.value,
            span: knob.hint.span.clone(),
        };
    }
    if argument.get::<crate::hole::Hole>().is_some() {
        return Feed::Missing;
    }
    if let Some((Float(x), ())) = argument.get::<Float>() {
        return Feed::Literal(format!("{x:?}"));
    }
    if let Some((Int(n), ())) = argument.get::<Int>() {
        return Feed::Literal(n.to_string());
    }
    Feed::Expression(shortened(text(argument, &names(scope))))
}

/// The rows of an expression node: each definition or parameter it reads, each knob in it.
fn reads(value: &Term, scope: &[Bound]) -> Vec<InputRow> {
    let mut rows: Vec<InputRow> = Vec::new();
    collect(value, 0, scope, &mut rows);
    rows
}

fn collect(term: &Term, depth: i32, scope: &[Bound], rows: &mut Vec<InputRow>) {
    if let Some((Param(k), ())) = term.get::<Param>() {
        if *k >= depth {
            let fed = feed(&Term::new(Param(*k - depth), ()), scope);
            let name = match &fed {
                Feed::Node(n) => n.clone(),
                Feed::Parameter(i) => match bound(scope, *k - depth) {
                    Some(Bound::Parameter { name, .. }) => name.clone(),
                    _ => format!("parameter {i}"),
                },
                _ => return,
            };
            if !rows.iter().any(|r| r.feed == fed) {
                rows.push(InputRow {
                    name,
                    ty: String::new(),
                    control: Control::default(),
                    feed: fed,
                    argument: None,
                });
            }
        }
        return;
    }
    if let Some((knob, ())) = term.get::<Knob>() {
        rows.push(InputRow {
            name: "knob".into(),
            ty: "Num 1".into(),
            control: knob.overrides.clone(),
            feed: Feed::Knob {
                value: knob.value,
                span: knob.hint.span.clone(),
            },
            argument: None,
        });
        return;
    }
    let inner = depth + term.binders();
    term.clone().map_children(&mut |child| {
        collect(&child, inner, scope, rows);
        child
    });
}

/// A function definition's inside: its parameters as boundaries, its body's nodes.
fn function_inside(value: &Term, ty: &Term, scope: &[Bound], cx: &Checker) -> Option<EditorGraph> {
    let body = value.get::<Lam>().map(|(_, b)| b.clone()).or_else(|| {
        value
            .get::<LamOf>()
            .and_then(|(_, (_, l))| l.get::<Lam>().map(|(_, b)| b.clone()))
    })?;
    let name = value
        .get::<Lam>()
        .map(|(l, _)| l.0.clone())
        .or_else(|| value.get::<LamOf>().map(|(l, _)| l.0.clone()))
        .and_then(|h| h.name)
        .map_or("x".to_owned(), |n| n.to_string());
    let parameter_ty = ty
        .get::<Pi>()
        .map_or(String::new(), |(_, (domain, _))| cx.show(domain));
    let mut inner = EditorGraph {
        parameters: vec![(name, parameter_ty)],
        ..EditorGraph::default()
    };
    let mut scope: Vec<Bound> = scope.to_vec();
    scope.push(Bound::Parameter {
        index: 0,
        name: inner.parameters[0].0.clone(),
    });
    inner_walk(&body, &mut scope, &mut inner);
    Some(inner)
}

/// The definitions of a function's body, untyped (their types need the parameter's value).
fn inner_walk(term: &Term, scope: &mut Vec<Bound>, graph: &mut EditorGraph) {
    if let Some((lam, body, value)) = definition(term) {
        let name = lam.name.as_deref().unwrap_or("_").to_owned();
        graph.nodes.push(untyped_node(
            &name,
            &unannotated(&value),
            lam.span.clone(),
            scope,
        ));
        scope.push(Bound::Definition {
            name,
            pixel: false,
            parameters: Vec::new(),
        });
        inner_walk(&body, scope, graph);
        scope.pop();
        return;
    }
    graph
        .nodes
        .push(untyped_node(RESULT, term, term.span(), scope));
    graph.outputs.push(RESULT.into());
    wire_up(graph);
}

fn untyped_node(
    key: &str,
    value: &Term,
    span: Option<Range<usize>>,
    scope: &[Bound],
) -> EditorNode {
    let (callee, inputs, text) = match call(value) {
        Some((builtin, arguments)) if !is_arithmetic(&builtin) => {
            let rows = builtin
                .constant
                .parameters
                .iter()
                .zip(&arguments)
                .enumerate()
                .map(|(index, (p, a))| InputRow {
                    name: p.name.clone(),
                    ty: short(&p.ty),
                    control: p.control.clone(),
                    feed: feed(a, scope),
                    argument: Some(index),
                })
                .collect();
            (Some(builtin.name.clone()), rows, None)
        }
        _ => (None, reads(value, scope), Some(text(value, &names(scope)))),
    };
    EditorNode {
        key: key.into(),
        title: key.into(),
        callee,
        inputs,
        ty: String::new(),
        kind: NodeKind::Number,
        live: Live::Nothing,
        text,
        inner: None,
        span,
        probe: None,
    }
}

/// The wires of a graph: from each node a row reads.
fn wire_up(graph: &mut EditorGraph) {
    let mut wires = Vec::new();
    for node in &graph.nodes {
        for (input, row) in node.inputs.iter().enumerate() {
            if let Feed::Node(from) = &row.feed {
                wires.push(EditorWire {
                    from: from.clone(),
                    to: node.key.clone(),
                    input,
                });
            }
        }
    }
    graph.wires = wires;
}

/// The binding of de Bruijn index `k` in `scope` (innermost last).
fn bound(scope: &[Bound], k: i32) -> Option<&Bound> {
    let at = scope.len() as i32 - 1 - k;
    usize::try_from(at).ok().and_then(|i| scope.get(i))
}

/// The names in scope, innermost last.
fn names(scope: &[Bound]) -> Vec<String> {
    scope
        .iter()
        .map(|b| match b {
            Bound::Definition { name, .. } => name.clone(),
            Bound::Parameter { name, .. } => name.clone(),
        })
        .collect()
}

/// A node's kind, by its type and what it reads.
fn kind_of(ty: &Term, value: &Term, scope: &[Bound], roles: TypeRoles) -> NodeKind {
    if ty.get::<Pi>().is_some() {
        return NodeKind::Signal;
    }
    if ty.get::<Tup>().is_some() {
        return NodeKind::Record;
    }
    if let Some((named, _)) = ty.get::<crate::module_types::NamedType>() {
        return match roles(&named.name) {
            ColourRole::Signal => NodeKind::Signal,
            _ => NodeKind::Track,
        };
    }
    if reads_position(value, 0, scope) {
        NodeKind::Field
    } else {
        NodeKind::Number
    }
}

/// Whether a term reads a per-pixel given, itself or through a definition that does.
fn reads_position(term: &Term, depth: i32, scope: &[Bound]) -> bool {
    if let Some((given, ())) = term.get::<Given>() {
        return matches!(given.role, Role::Pixel { .. });
    }
    if let Some((Param(k), ())) = term.get::<Param>() {
        return *k >= depth
            && matches!(
                bound(scope, *k - depth),
                Some(Bound::Definition { pixel: true, .. })
            );
    }
    let inner = depth + term.binders();
    let mut found = false;
    term.clone().map_children(&mut |child| {
        found = found || reads_position(&child, inner, scope);
        child
    });
    found
}

/// A value as text with the names in scope: calls as `name a b`, operators kept as calls.
pub fn text(term: &Term, scope: &[String]) -> String {
    Text {
        scope: scope.to_vec(),
    }
    .of(term, 0)
}

struct Text {
    scope: Vec<String>,
}

impl Text {
    fn of(&self, term: &Term, depth: usize) -> String {
        if let Some((Param(k), ())) = term.get::<Param>() {
            let at = self.scope.len() as i64 + depth as i64 - 1 - i64::from(*k);
            return usize::try_from(at)
                .ok()
                .and_then(|i| self.scope.get(i))
                .cloned()
                .unwrap_or_else(|| format!("#{k}"));
        }
        if let Some((knob, ())) = term.get::<Knob>() {
            return format!("knob {:?}", knob.value);
        }
        if let Some((given, ())) = term.get::<Given>() {
            return given_text(given);
        }
        if let Some(builtin) = constant_of(term) {
            return builtin.name.clone();
        }
        if let Some(infix) = self.infix(term, depth) {
            return infix;
        }
        if let Some((field, [record])) = term.get::<crate::kernel::LabelProject>() {
            return format!("{}.{}", self.of(record, depth), field.label);
        }
        if let Some((_, (tuple, [index]))) = term.get::<crate::kernel::Project>() {
            return format!("{}.{}", self.of(tuple, depth), self.of(index, depth));
        }
        if let Some(name) = whole_given(term) {
            return name;
        }
        if let Some((labelled, [contents])) = term.get::<crate::kernel::Labelled>() {
            return format!("{}: {}", labelled.label, self.of(contents, depth));
        }
        if let Some((_, [contents])) = term.get::<crate::kernel::Boxed>() {
            return format!("{{{}}}", self.of(contents, depth));
        }
        if let Some((_, (head, [argument]))) = term.get::<Apply>() {
            let argument = self.of(argument, depth);
            let argument = if argument.contains(' ') {
                format!("({argument})")
            } else {
                argument
            };
            return format!("{} {argument}", self.of(head, depth));
        }
        if let Some((_, elements)) = term.get::<Tup>() {
            let elements: Vec<String> = elements.iter().map(|e| self.of(e, depth)).collect();
            return format!("({})", elements.join(", "));
        }
        term.to_string()
    }
}

/// The operators written as such in the source.
const INFIX: [(&str, &str); 4] = [("add", "+"), ("sub", "-"), ("mul", "*"), ("div", "/")];
/// Longest text an expression row shows; a node shows its whole text.
pub const MAX_TEXT: usize = 28;

impl Text {
    /// `a + b` for an operator applied to two arguments.
    fn infix(&self, term: &Term, depth: usize) -> Option<String> {
        let (_, (head, [right])) = term.get::<Apply>()?;
        let (_, (head, [left])) = head.get::<Apply>()?;
        let name = constant_of(head)?.name.clone();
        let (_, symbol) = INFIX.iter().find(|(n, _)| *n == name)?;
        let side = |t: &Term| {
            let text = self.of(t, depth);
            if text.contains(' ') {
                format!("({text})")
            } else {
                text
            }
        };
        Some(format!("{} {symbol} {}", side(left), side(right)))
    }
}

/// The name of a tuple of all the components of one given (`(p.x, p.y, p.z)` is `p`).
fn whole_given(term: &Term) -> Option<String> {
    let (_, elements) = term.get::<Tup>()?;
    let names: Vec<String> = elements
        .iter()
        .map(|e| e.get::<Given>().map(|(g, _)| given_text(g)))
        .collect::<Option<_>>()?;
    (names.iter().all(|n| *n == names[0])).then(|| names[0].clone())
}

/// `text`, cut at `MAX_TEXT` characters.
pub fn shortened(text: String) -> String {
    match text.char_indices().nth(MAX_TEXT) {
        Some((at, _)) => format!("{} ..", &text[..at]),
        None => text,
    }
}

fn given_text(given: &Given) -> String {
    match &given.role {
        Role::Pixel { name, .. } | Role::Frame { name, .. } | Role::Track { name, .. } => {
            name.to_string()
        }
        _ => "given".into(),
    }
}

/// A module type, short.
fn short(ty: &nagelfluh_module::Type) -> String {
    use nagelfluh_module::{Type, Width};
    let width = |w: &Width| match w {
        Width::Literal(n) => n.to_string(),
        Width::Variable(v) => v.clone(),
    };
    match ty {
        Type::Nat => "Nat".into(),
        Type::Bool => "Bool".into(),
        Type::Num(w) => format!("Num {}", width(w)),
        Type::Named { name, .. } => name.clone(),
        Type::Function { parameter, result } => {
            format!("{} -> {}", short(parameter), short(result))
        }
        Type::Record(fields) => {
            let fields: Vec<String> = fields
                .iter()
                .map(|f| format!("{}: {}", f.label, short(&f.ty)))
                .collect();
            format!("({})", fields.join(", "))
        }
        Type::Boxed(inner) => format!("{{{}}}", short(inner)),
    }
}
