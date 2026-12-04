//! The program as a node editor sees it: plain data built from the source's outline and the
//! checked program. Every definition, the provided result and every input label is a node,
//! keyed by name (`RESULT`, `given <label>`). A node's type is the checked type of its
//! definition, the program up to it run one level up, printed; its kind and what it can show
//! live come from what that type is, and the colour role a module declares for a base type,
//! never from a name. A value that is one application of a name has a row per argument: a
//! builtin's from the module's declaration, another function's from its domain. Any other value
//! is one node with its text and a row per definition, parameter, input and knob it reads. A
//! function definition carries its inside as an inner graph. The check's findings sit on the
//! nodes they fall in. A probe is the program up to a definition, providing it, which
//! `compile_probe` compiles. Works on a program with findings, holes, and errors the parser
//! recovers from. Knows the parser's outline, the kernel's values and types, and the scene
//! compiler; nothing of a UI. Over 300 lines: one projection of a program into nodes, rows,
//! feeds and types, which share the scope of names and the program's prefixes.

use std::{cell::RefCell, sync::Arc};

use nagelfluh_module::{ColourRole, Control, Type};

use crate::{
    builtin::declared_parameters,
    host::Host,
    kernel::{
        BaseType, Boxed, Builtin, Closure, FilterFunction, FindingKind, Identities, Iterate,
        Literal, Named, Number, OpaqueType, Program, Severity, Term, Text, alternatives, apply,
        base_type, cod, dom, evaluate, get, nothing, sum, tuple, unknowns, unknowns_in,
    },
    parse::{
        ArgumentForm, Call, Outline, OutlineDefinition, OutlineFunction, OutlineKnob, OutlineValue,
        Parsed, Setting, Span, Supply, SyntaxError, core_environment, evaluate_parsed, outline,
        parse_file_recovering, print, unknowns_of_givens,
    },
    residual::Stage,
    scene::{CompileError, Compiled, Source, compile},
};

/// The key of the provided result, and of a function's.
pub const RESULT: &str = "result";
/// The keys of input nodes start so: `given p`. A name cannot hold a space.
pub const GIVEN: &str = "given ";
/// The name a probe's own inputs are bound to, numbered when the program defines it.
const PROBE_INPUTS: &str = "probe_inputs";
/// Longest text an expression row shows; a node shows its whole text.
pub const MAX_TEXT: usize = 28;

/// A graph of nodes: the program's, or a function definition's inside.
#[derive(Clone, Debug, Default)]
pub struct EditorGraph {
    pub nodes: Vec<EditorNode>,
    pub wires: Vec<EditorWire>,
    /// Keys of the nodes whose values leave this graph.
    pub outputs: Vec<String>,
    /// Inside a function: its parameters, by name and type, outermost first.
    pub parameters: Vec<(String, String)>,
    /// Errors of the source the parser recovered from, the program's only.
    pub errors: Vec<SyntaxError>,
    /// Findings of the check outside every node, the program's only.
    pub findings: Vec<NodeFinding>,
}

#[derive(Clone, Debug)]
pub struct EditorNode {
    /// The definition's name, `RESULT`, or `GIVEN` and the input's label.
    pub key: String,
    pub title: String,
    /// The name or member the value applies, as written, if it is one application.
    pub callee: Option<String>,
    pub inputs: Vec<InputRow>,
    /// The checked type, in surface syntax, each literal shown as its base type (`shown`).
    pub ty: String,
    pub kind: NodeKind,
    /// The colour role a module declares for the node's base type.
    pub role: Option<ColourRole>,
    /// The input labels its value depends on, in the order of the inputs, from the value run on
    /// unknowns of them; empty inside a function.
    pub depends: Vec<String>,
    pub live: Live,
    /// The value's text, for a node that is not one application.
    pub text: Option<String>,
    pub inner: Option<EditorGraph>,
    /// Where the name is written; the given for an input.
    pub span: Option<Span>,
    /// The whole statement.
    pub statement: Option<Span>,
    pub findings: Vec<NodeFinding>,
    /// The program up to this definition, providing it; none inside a function and for an
    /// input.
    pub probe: Option<Probe>,
}

/// One input row: a parameter of the function applied, or something an expression reads.
#[derive(Clone, Debug)]
pub struct InputRow {
    pub name: String,
    pub ty: String,
    pub control: Control,
    pub feed: Feed,
    /// The position of the argument this row shows; none for a row an expression reads.
    pub argument: Option<usize>,
}

/// What feeds a row.
#[derive(Clone, Debug, PartialEq)]
pub enum Feed {
    /// Another node's value, by key.
    Node(String),
    /// The enclosing function's parameter `i`, outermost 0.
    Parameter(usize),
    /// A knob: its value and the span of its number.
    Knob { value: f64, span: Span },
    /// A literal, as written.
    Literal(String),
    /// A larger expression, as text.
    Expression(String),
    /// A hole: nothing connected yet; the row's type says what it needs.
    Missing,
}

/// What a node's value is, from its type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NodeKind {
    /// A number or a tuple of `width` numbers.
    Numbers {
        width: usize,
    },
    Function,
    Record,
    /// A value of a base type the language cannot look into: a whole-track value.
    Track,
    /// More than one alternative.
    Sum,
    /// `!`: no value, or a check that stopped.
    Nothing,
    Other,
}

/// What a node can show live.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Live {
    /// A value per frame.
    Frame,
    /// A whole-track curve.
    Curve,
    Nothing,
}

/// A finding of the check on a node: what, how bad, where.
#[derive(Clone, Debug, PartialEq)]
pub struct NodeFinding {
    pub kind: FindingKind,
    pub severity: Severity,
    pub span: Option<Span>,
}

/// A wire from `from`'s value to row `input` of `to`.
#[derive(Clone, Debug, PartialEq)]
pub struct EditorWire {
    pub from: String,
    pub to: String,
    pub input: usize,
}

/// The program up to a definition: `prefix`, then `provide name;`.
#[derive(Clone, Debug, PartialEq)]
pub struct Probe {
    pub prefix: String,
    pub name: String,
}

impl Probe {
    /// The source providing the value, or its number `component`.
    pub fn source(&self, component: Option<usize>) -> String {
        match component {
            None => format!("{}\nprovide {};\n", self.prefix, self.name),
            Some(i) => format!("{}\nprovide {}.{i};\n", self.prefix, self.name),
        }
    }

    /// The source providing the value read by `module.reader` at the input `time`, a number:
    /// a whole-track value read at a time. It states the input it needs and uses the reader's
    /// module, so it compiles to one number per frame.
    pub fn read_at(&self, module: &str, reader: &str, time: &str) -> String {
        let outline = crate::parse::outline(&self.prefix);
        let used = outline.uses.iter().any(|u| u.name == module);
        let taken = |name: &str| outline.definitions.iter().any(|d| d.name == name);
        let inputs = (0..)
            .map(|n| match n {
                0 => PROBE_INPUTS.to_owned(),
                n => format!("{PROBE_INPUTS}_{n}"),
            })
            .find(|n| !taken(n))
            .expect("a free name among infinitely many");
        let using = match used {
            true => String::new(),
            false => format!("use {module};\n"),
        };
        format!(
            "{}\n{using}{inputs} = given ({time}: Num);\n\
             provide {module}.{reader} {} {inputs}.{time};\n",
            self.prefix, self.name
        )
    }
}

#[derive(Debug, Clone, thiserror::Error)]
pub enum EditorError {
    #[error("{}", .0.first().map_or("syntax error".to_owned(), ToString::to_string))]
    Syntax(Vec<SyntaxError>),
}

#[derive(Debug, Clone, thiserror::Error)]
pub enum ProbeError {
    #[error("no probe")]
    NoProbe,
    /// What a probe shows: a number, or a tuple of numbers as that many values.
    #[error("cannot show a value of type {ty}")]
    CannotShow { ty: String, kind: NodeKind },
    #[error(transparent)]
    Compile(#[from] Box<CompileError>),
}

/// The probe of `node` compiled: one program for a number, one per number of a tuple of
/// numbers.
pub fn compile_probe(
    node: &EditorNode,
    sources: &[Source],
    host: &Host,
) -> Result<Vec<Compiled>, ProbeError> {
    let probe = node.probe.as_ref().ok_or(ProbeError::NoProbe)?;
    let components: Vec<Option<usize>> = match node.kind {
        NodeKind::Numbers { width: 1 } => vec![None],
        NodeKind::Numbers { width } => (0..width).map(Some).collect(),
        kind => {
            return Err(ProbeError::CannotShow {
                ty: node.ty.clone(),
                kind,
            });
        }
    };
    components
        .into_iter()
        .map(|component| {
            compile(&probe.source(component), sources, host).map_err(|e| Box::new(e).into())
        })
        .collect()
}

/// The editor's graph of `source`, with the modules of `host`. An error only when the parser
/// keeps nothing of the source.
pub fn editor_graph(source: &str, host: &Host) -> Result<EditorGraph, EditorError> {
    let (parsed, errors) = parse_file_recovering(source, &core_environment(), host);
    let Some(parsed) = parsed else {
        return Err(EditorError::Syntax(errors));
    };
    let outline = outline(source);
    let (chain, _) = top_level(&parsed.program);
    let mut identities = Identities::new();
    let inputs = inputs_of(&parsed, &mut identities);
    let given_records = given_records(&outline, &parsed);
    let builder = Builder {
        source,
        outline: &outline,
        host,
        findings: placed_findings(&parsed),
        uses: outline.uses.len(),
        aligned: chain.len() == outline.uses.len() + outline.definitions.len(),
        chain,
        parsed,
        identities: RefCell::new(identities),
        inputs,
        given_records,
    };
    let mut graph = builder.program(builder.outline);
    graph.errors = errors;
    let in_nodes = |f: &NodeFinding| graph.nodes.iter().any(|n| n.findings.contains(f));
    let outside: Vec<NodeFinding> = builder
        .findings
        .iter()
        .filter(|f| !in_nodes(f))
        .cloned()
        .collect();
    graph.findings = outside;
    Ok(graph)
}

/// The top-level values of a parsed file, `use` lines first, and what it provides.
fn top_level(program: &Program) -> (Vec<Arc<Program>>, Program) {
    let mut chain = Vec::new();
    let mut at = program;
    while let Program::Define { value, body } = at {
        chain.push(value.clone());
        at = body;
    }
    (chain, at.clone())
}

/// The check's findings, each with its span.
fn placed_findings(parsed: &Parsed) -> Vec<NodeFinding> {
    let Ok(checked) = evaluate_parsed(parsed, Supply::Types) else {
        return Vec::new();
    };
    checked
        .findings
        .into_iter()
        .map(|finding| NodeFinding {
            severity: finding.severity(),
            span: finding.place.and_then(|place| parsed.span(place)),
            kind: finding.kind,
        })
        .collect()
}

/// A name in scope where a node is built.
#[derive(Clone)]
enum Bound {
    /// A top-level definition: its key and its index among the top-level values.
    Top {
        name: String,
        index: usize,
    },
    /// A definition inside a function.
    Inner {
        name: String,
    },
    Parameter {
        name: String,
        position: usize,
    },
}

impl Bound {
    fn name(&self) -> &str {
        match self {
            Bound::Top { name, .. } | Bound::Inner { name } | Bound::Parameter { name, .. } => name,
        }
    }
}

/// What a node is built from: its key, statement, value, type and scope.
struct Written<'o> {
    key: String,
    name_span: Option<Span>,
    statement: Span,
    value: &'o OutlineValue,
    type_of: Term,
}

struct Builder<'a> {
    source: &'a str,
    outline: &'a Outline,
    host: &'a Host,
    parsed: Parsed,
    /// The top-level values, `use` lines first.
    chain: Vec<Arc<Program>>,
    uses: usize,
    /// Whether `chain` has one value per statement of the outline; types need it.
    aligned: bool,
    findings: Vec<NodeFinding>,
    /// Unknowns for runs on unknowns and the arguments applied to find domains, never two
    /// alike.
    identities: RefCell<Identities>,
    /// Unknowns of the givens, and the label of each unknown's identity, for what a value
    /// depends on.
    inputs: Option<Inputs>,
    /// The definitions whose value is a `given`, with the labels written in it.
    given_records: Vec<(String, Vec<String>)>,
}

impl Builder<'_> {
    /// The graph of the whole program: inputs, definitions, result.
    fn program(&self, outline: &Outline) -> EditorGraph {
        let mut graph = EditorGraph::default();
        graph.nodes.extend(self.given_nodes());
        let mut scope = Vec::new();
        for (position, definition) in outline.definitions.iter().enumerate() {
            let index = self.uses + position;
            let written = Written {
                key: definition.name.clone(),
                name_span: Some(definition.name_span.clone()),
                statement: definition.statement_span.clone(),
                value: &definition.value,
                type_of: self.top_type(index),
            };
            let mut node = self.node(&written, &scope);
            node.depends = self.depends(index + 1, Program::Variable(0));
            node.probe = Some(Probe {
                prefix: self.source[..definition.statement_span.end].to_owned(),
                name: definition.name.clone(),
            });
            node.inner = self.top_function(definition, index, &scope);
            if let Some(arrow) = node.inner.as_ref().and_then(arrow_of) {
                node.ty = arrow;
            }
            graph.nodes.push(node);
            scope.push(Bound::Top {
                name: definition.name.clone(),
                index,
            });
        }
        if let Some(provided) = &outline.provided {
            let written = Written {
                key: RESULT.into(),
                name_span: None,
                statement: provided.statement_span.clone(),
                value: &provided.value,
                type_of: self.top_type(self.chain.len()),
            };
            let mut node = self.node(&written, &scope);
            node.depends = self.depends(self.chain.len(), top_level(&self.parsed.program).1);
            node.probe =
                Some(self.result_probe(outline, provided.statement_span.start, &provided.value));
            graph.nodes.push(node);
            graph.outputs.push(RESULT.into());
        }
        wire_up(&mut graph);
        graph
    }

    /// The result's probe: the program before `provide`, its value defined under a free name.
    fn result_probe(&self, outline: &Outline, provide: usize, value: &OutlineValue) -> Probe {
        let taken = |name: &str| outline.definitions.iter().any(|d| d.name == name);
        let name = (0..)
            .map(|n| format!("{RESULT}_{n}"))
            .find(|n| !taken(n))
            .expect("a free name among infinitely many");
        Probe {
            prefix: format!(
                "{}{name} = {};",
                &self.source[..provide],
                &self.source[value.span.clone()]
            ),
            name,
        }
    }

    /// One node per input label, of the label's type.
    fn given_nodes(&self) -> Vec<EditorNode> {
        self.parsed
            .givens
            .iter()
            .enumerate()
            .map(|(position, given)| {
                let label = given.label.clone().unwrap_or_else(|| position.to_string());
                let type_of = evaluate(&given.type_of, &[]).unwrap_or_else(|_| nothing());
                let (kind, role, live) = self.classify(&type_of);
                EditorNode {
                    key: format!("{GIVEN}{label}"),
                    title: label.clone(),
                    callee: None,
                    inputs: Vec::new(),
                    ty: shown(&type_of),
                    kind,
                    role,
                    depends: vec![label],
                    live,
                    text: None,
                    inner: None,
                    span: Some(given.span.clone()),
                    statement: None,
                    findings: Vec::new(),
                    probe: None,
                }
            })
            .collect()
    }

    /// The checked type of top-level value `index`, the provided one at `chain.len()`.
    fn top_type(&self, index: usize) -> Term {
        if !self.aligned {
            return nothing();
        }
        let body = match index < self.chain.len() {
            true => Program::Variable(0),
            false => top_level(&self.parsed.program).1,
        };
        let upto = (index + 1).min(self.chain.len());
        let parsed = Parsed {
            program: self.prefix(upto, body),
            ..self.parsed.clone()
        };
        let checked = evaluate_parsed(&parsed, Supply::Types).ok();
        checked.and_then(|ran| ran.value).unwrap_or_else(nothing)
    }

    /// The first `count` top-level values around `body`.
    fn prefix(&self, count: usize, body: Program) -> Program {
        self.chain[..count]
            .iter()
            .rev()
            .fold(body, |body, value| Program::Define {
                value: value.clone(),
                body: Arc::new(body),
            })
    }

    /// `program` after the first `count` top-level values, run on unknowns of the inputs.
    fn on_unknowns(&self, count: usize, program: Program) -> Option<Term> {
        let parsed = Parsed {
            program: self.prefix(count, program),
            ..self.parsed.clone()
        };
        let mut identities = self.identities.borrow_mut();
        let ran = evaluate_parsed(&parsed, Supply::Unknowns(&mut identities)).ok()?;
        ran.value
    }

    /// The input labels `program` after the first `count` top-level values depends on: the
    /// labels of the unknowns of the givens its value, run on them, holds.
    fn depends(&self, count: usize, program: Program) -> Vec<String> {
        let Some((givens, labels)) = &self.inputs else {
            return Vec::new();
        };
        if !self.aligned {
            return Vec::new();
        }
        let parsed = Parsed {
            program: self.prefix(count, program),
            ..self.parsed.clone()
        };
        let Some(value) = evaluate_parsed(&parsed, Supply::Values(givens))
            .ok()
            .and_then(|ran| ran.value)
        else {
            return Vec::new();
        };
        let read = unknowns_in(&value);
        let mut depends: Vec<String> = Vec::new();
        for (identity, label) in labels {
            if read.contains(identity) && !depends.contains(label) {
                depends.push(label.clone());
            }
        }
        depends
    }

    /// A fresh unknown of `type_of`.
    fn unknown_of(&self, type_of: &Term) -> Option<Term> {
        unknowns(type_of, &mut self.identities.borrow_mut()).ok()
    }

    fn node(&self, written: &Written, scope: &[Bound]) -> EditorNode {
        let (kind, role, live) = self.classify(&written.type_of);
        let value = written.value;
        let (callee, inputs, text) = match &value.call {
            Some(call) => (Some(call.head.clone()), self.call_rows(call, scope), None),
            None => (
                None,
                self.read_rows(value, scope),
                Some(self.source[value.span.clone()].to_owned()),
            ),
        };
        let title = match (&callee, written.key.as_str()) {
            (Some(callee), RESULT) => callee.clone(),
            (Some(callee), key) => format!("{key}: {callee}"),
            (None, key) => key.to_owned(),
        };
        let within = |f: &&NodeFinding| {
            f.span
                .as_ref()
                .is_some_and(|s| written.statement.contains(&s.start))
        };
        EditorNode {
            key: written.key.clone(),
            title,
            callee,
            inputs,
            ty: shown(&written.type_of),
            kind,
            role,
            depends: Vec::new(),
            live,
            text,
            inner: None,
            span: written.name_span.clone(),
            statement: Some(written.statement.clone()),
            findings: self.findings.iter().filter(within).cloned().collect(),
            probe: None,
        }
    }

    /// Kind, colour role and what can be shown live, from a type.
    fn classify(&self, type_of: &Term) -> (NodeKind, Option<ColourRole>, Live) {
        let kind = kind_of(type_of);
        let role = match kind {
            NodeKind::Track => {
                opaque(type_of).and_then(|t| self.host.colour_role(&t.module, &t.name))
            }
            _ => None,
        };
        let live = match (kind, role) {
            (NodeKind::Numbers { .. }, _) => Live::Frame,
            (NodeKind::Track, Some(ColourRole::Signal)) => Live::Curve,
            _ => Live::Nothing,
        };
        (kind, role, live)
    }

    /// A row per argument of an application.
    fn call_rows(&self, call: &Call, scope: &[Bound]) -> Vec<InputRow> {
        let parameters = self.parameters_of(call, scope);
        call.arguments
            .iter()
            .enumerate()
            .map(|(position, argument)| {
                let (name, ty, control) = parameters.get(position).cloned().unwrap_or_else(|| {
                    (
                        format!("argument {}", position + 1),
                        String::new(),
                        Control::default(),
                    )
                });
                InputRow {
                    name,
                    ty,
                    control,
                    feed: self.feed(&argument.form, &argument.span, scope),
                    argument: Some(position),
                }
            })
            .collect()
    }

    /// The parameters of what a call applies: a module constant's as declared; a function's
    /// from its domain, applied to an unknown of it for the next, named as written when the
    /// function is defined in the file.
    fn parameters_of(&self, call: &Call, scope: &[Bound]) -> Vec<(String, String, Control)> {
        let Some(function) = self.head_value(&call.head, scope) else {
            return Vec::new();
        };
        if let Some(declared_parameters) = declared_parameters(&function) {
            return declared_parameters
                .iter()
                .map(|p| (p.name.clone(), declared(&p.ty), p.control.clone()))
                .collect();
        }
        let names = self.parameter_names(&call.head);
        let mut parameters = Vec::new();
        let mut function = function;
        for position in 0..call.arguments.len() {
            let Ok(domain) = dom(&function) else { break };
            let name = names
                .get(position)
                .cloned()
                .unwrap_or_else(|| format!("argument {}", position + 1));
            parameters.push((name, print(&domain), Control::default()));
            let Some(argument) = self.unknown_of(&domain) else {
                break;
            };
            let Ok(next) = apply(&function, &argument) else {
                break;
            };
            function = next;
        }
        parameters
    }

    /// The names of the parameters of a function the file defines at the top level.
    fn parameter_names(&self, head: &str) -> Vec<String> {
        let found = self.outline.definitions.iter().find(|d| d.name == head);
        found
            .and_then(|d| d.value.function.as_ref())
            .map_or_else(Vec::new, |f| {
                f.parameters.iter().map(|p| p.name.clone()).collect()
            })
    }

    /// The value of a call's head: a top-level definition in scope, a member of one (`m.f`,
    /// `m` a `use` or a definition), or a name of the core.
    fn head_value(&self, head: &str, scope: &[Bound]) -> Option<Term> {
        let (base, member) = match head.split_once('.') {
            Some((base, member)) => (base, Some(member)),
            None => (head, None),
        };
        let value = match self.top_index(base, scope) {
            Some(index) => self.on_unknowns(index + 1, Program::Variable(0))?,
            None if scope.iter().any(|b| b.name() == base) => return None,
            None => core_environment().get(base)?.clone(),
        };
        match member {
            Some(label) => get(&value, label).ok(),
            None => Some(value),
        }
    }

    /// The index among the top-level values of the name `name` read in `scope`: a definition,
    /// or a `use` line.
    fn top_index(&self, name: &str, scope: &[Bound]) -> Option<usize> {
        match scope.iter().rev().find(|b| b.name() == name) {
            Some(Bound::Top { index, .. }) => Some(*index),
            Some(_) => None,
            None => self.outline.uses.iter().position(|u| u.name == name),
        }
    }

    fn feed(&self, form: &ArgumentForm, span: &Span, scope: &[Bound]) -> Feed {
        match form {
            ArgumentForm::Name(name) => match scope.iter().rev().find(|b| b.name() == name) {
                Some(Bound::Top { name, .. } | Bound::Inner { name }) => Feed::Node(name.clone()),
                Some(Bound::Parameter { position, .. }) => Feed::Parameter(*position),
                None => Feed::Expression(name.clone()),
            },
            ArgumentForm::Knob(knob) => Feed::Knob {
                value: knob.value,
                span: knob.span.clone(),
            },
            ArgumentForm::Number(_) => Feed::Literal(self.source[span.clone()].to_owned()),
            ArgumentForm::Hole => Feed::Missing,
            ArgumentForm::Expression => {
                let written = self.source[span.clone()].trim();
                match self.given_read(written, scope) {
                    Some(label) => Feed::Node(format!("{GIVEN}{label}")),
                    None => Feed::Expression(shortened(written)),
                }
            }
        }
    }

    /// The label of `record.label` written as an argument, when `record` is a top-level
    /// definition whose value is a `given` with that label: a read of that input.
    fn given_read(&self, written: &str, scope: &[Bound]) -> Option<String> {
        let (record, label) = written.split_once('.')?;
        let bound = scope.iter().rev().find(|b| b.name() == record)?;
        let Bound::Top { name, .. } = bound else {
            return None;
        };
        let (_, labels) = self.given_records.iter().find(|(n, _)| n == name)?;
        labels.iter().find(|l| *l == label).cloned()
    }

    /// The rows of an expression: each definition and parameter it reads, each input written
    /// in it, each knob in it.
    fn read_rows(&self, value: &OutlineValue, scope: &[Bound]) -> Vec<InputRow> {
        let mut rows = Vec::new();
        for name in &value.reads {
            let feed = match scope.iter().rev().find(|b| b.name() == name) {
                Some(Bound::Top { name, .. } | Bound::Inner { name }) => Feed::Node(name.clone()),
                Some(Bound::Parameter { position, .. }) => Feed::Parameter(*position),
                None => continue,
            };
            rows.push(read_row(name.clone(), feed));
        }
        let givens = self.parsed.givens.iter().enumerate();
        for (position, given) in givens.filter(|(_, g)| value.span.contains(&g.span.start)) {
            let label = given.label.clone().unwrap_or_else(|| position.to_string());
            rows.push(read_row(
                label.clone(),
                Feed::Node(format!("{GIVEN}{label}")),
            ));
        }
        for knob in &value.knobs {
            rows.push(InputRow {
                name: "knob".into(),
                ty: "Num".into(),
                control: control_of(knob),
                feed: Feed::Knob {
                    value: knob.value,
                    span: knob.span.clone(),
                },
                argument: None,
            });
        }
        rows
    }

    /// The inner graph of a top-level function definition.
    fn top_function(
        &self,
        definition: &OutlineDefinition,
        index: usize,
        scope: &[Bound],
    ) -> Option<EditorGraph> {
        let function = definition.value.function.as_ref()?;
        let value = (self.aligned && index < self.chain.len()).then(|| self.chain[index].clone());
        Some(self.inside(function, value.as_deref(), index, scope))
    }

    /// The inside of `function`, whose program is `program` when known, defined as top-level
    /// value `index`: its parameters as boundaries, its definitions and its result as nodes.
    fn inside(
        &self,
        function: &OutlineFunction,
        program: Option<&Program>,
        index: usize,
        scope: &[Bound],
    ) -> EditorGraph {
        let lambdas = program.and_then(|p| lambdas(p, function.parameters.len()));
        let mut scope = scope.to_vec();
        for (position, parameter) in function.parameters.iter().enumerate() {
            scope.push(Bound::Parameter {
                name: parameter.name.clone(),
                position,
            });
        }
        let mut graph = EditorGraph::default();
        let mut parameter_types = Vec::new();
        for (position, definition) in function.definitions.iter().enumerate() {
            let types = lambdas
                .as_ref()
                .map(|l| self.inner_types(l, Some(position), index));
            let (type_of, domains) = types.unwrap_or_else(|| (nothing(), Vec::new()));
            parameter_types = domains;
            let written = Written {
                key: definition.name.clone(),
                name_span: Some(definition.name_span.clone()),
                statement: definition.statement_span.clone(),
                value: &definition.value,
                type_of,
            };
            graph.nodes.push(self.node(&written, &scope));
            scope.push(Bound::Inner {
                name: definition.name.clone(),
            });
        }
        let types = lambdas.as_ref().map(|l| self.inner_types(l, None, index));
        let (type_of, domains) = types.unwrap_or_else(|| (nothing(), Vec::new()));
        if !domains.is_empty() {
            parameter_types = domains;
        }
        let written = Written {
            key: RESULT.into(),
            name_span: None,
            statement: function.result.span.clone(),
            value: &function.result,
            type_of,
        };
        graph.nodes.push(self.node(&written, &scope));
        graph.outputs.push(RESULT.into());
        graph.parameters = function
            .parameters
            .iter()
            .enumerate()
            .map(|(position, p)| {
                let ty = parameter_types.get(position).map_or(String::new(), print);
                (p.name.clone(), ty)
            })
            .collect();
        wire_up(&mut graph);
        graph
    }

    /// The checked type of inner definition `position` (the result for `None`) of the
    /// function `lambdas` defined as top-level value `index`, and its parameters' types: the
    /// function cut after that definition and returning it, run on unknowns, applied to an
    /// unknown of each domain but the last, and its `cod`, the body one level up on the domain.
    fn inner_types(
        &self,
        lambdas: &Lambdas,
        position: Option<usize>,
        index: usize,
    ) -> (Term, Vec<Term>) {
        let body = match position {
            Some(position) => lambdas.definitions[..=position].iter().rev().fold(
                Program::Variable(0),
                |body, value| Program::Define {
                    value: value.clone(),
                    body: Arc::new(body),
                },
            ),
            None => lambdas.body.clone(),
        };
        let cut = lambdas
            .domains
            .iter()
            .rev()
            .fold(body, |body, domain| Program::Lambda {
                domain: domain.clone(),
                body: Arc::new(body),
            });
        let mut domains = Vec::new();
        let Some(mut function) = self.on_unknowns(index, cut) else {
            return (nothing(), domains);
        };
        for _ in 1..lambdas.domains.len() {
            let Some(next) = dom(&function).ok().and_then(|d| {
                let argument = self.unknown_of(&d)?;
                domains.push(d);
                apply(&function, &argument).ok()
            }) else {
                return (nothing(), domains);
            };
            function = next;
        }
        domains.extend(dom(&function).ok());
        (cod(&function).unwrap_or_else(|_| nothing()), domains)
    }
}

/// Unknowns of the givens, and the label of each unknown's identity.
type Inputs = (Vec<Term>, Vec<(u64, String)>);

/// Unknowns of the givens of `parsed`, and the label of each identity among them.
fn inputs_of(parsed: &Parsed, identities: &mut Identities) -> Option<Inputs> {
    let givens = unknowns_of_givens(parsed, identities).ok()?;
    let mut labels = Vec::new();
    for (position, (given, value)) in parsed.givens.iter().zip(&givens).enumerate() {
        let label = given.label.clone().unwrap_or_else(|| position.to_string());
        labels.extend(unknowns_in(value).into_iter().map(|i| (i, label.clone())));
    }
    Some((givens, labels))
}

/// The top-level definitions whose value is a `given`, each with the labels written in it.
fn given_records(outline: &Outline, parsed: &Parsed) -> Vec<(String, Vec<String>)> {
    outline
        .definitions
        .iter()
        .filter_map(|definition| {
            let span = &definition.value.span;
            let labels: Vec<String> = parsed
                .givens
                .iter()
                .filter(|g| span.contains(&g.span.start) && g.span.start == span.start)
                .filter_map(|g| g.label.clone())
                .collect();
            (!labels.is_empty()).then(|| (definition.name.clone(), labels))
        })
        .collect()
}

/// The stage of a node's value: the latest stage of the sources of the inputs it depends on,
/// `Stage::Constant` for none.
pub fn stage_of(node: &EditorNode, sources: &[Source]) -> Stage {
    node.depends
        .iter()
        .filter_map(|label| sources.iter().find(|s| &s.label == label))
        .map(|s| s.stage)
        .max()
        .unwrap_or(Stage::Constant)
}

/// A type as the editor shows it: each literal atom as its base type on its level, so a fully
/// known value's type reads `Num`, `(Num, Num, Num)`, not the lifted literal `2.958@1`. The
/// checked type itself is unchanged.
pub fn shown(type_of: &Term) -> String {
    print(&widened(type_of))
}

fn widened(term: &Term) -> Term {
    let words: Vec<Term> = alternatives(term)
        .iter()
        .map(|word| {
            let atoms: Vec<Term> = word.iter().map(widened_atom).collect();
            tuple(&atoms).unwrap_or_else(|_| nothing())
        })
        .collect();
    match words.len() {
        1 => words.into_iter().next().unwrap_or_else(nothing),
        _ => sum(&words).unwrap_or_else(|_| nothing()),
    }
}

fn widened_atom(atom: &Term) -> Term {
    if let Some((literal, ())) = atom.get::<Literal<Number>>() {
        return base_type::<Number>(literal.level);
    }
    if let Some((literal, ())) = atom.get::<Literal<Text>>() {
        return base_type::<Text>(literal.level);
    }
    if atom.get::<Boxed>().is_some() {
        return atom.clone().map_children(&mut |child| widened(&child));
    }
    atom.clone()
}

/// A function's program taken apart: its lambdas' domains, outermost first, the definitions
/// of the innermost body and the whole innermost body.
struct Lambdas {
    domains: Vec<Arc<Program>>,
    definitions: Vec<Arc<Program>>,
    body: Program,
}

/// `program` as `count` lambdas, places taken off.
fn lambdas(program: &Program, count: usize) -> Option<Lambdas> {
    let mut domains = Vec::new();
    let mut at = without_place(program);
    for _ in 0..count {
        let Program::Lambda { domain, body } = at else {
            return None;
        };
        domains.push(domain.clone());
        at = without_place(body);
    }
    let body = at.clone();
    let mut definitions = Vec::new();
    while let Program::Define { value, body } = at {
        definitions.push(value.clone());
        at = body;
    }
    Some(Lambdas {
        domains,
        definitions,
        body,
    })
}

fn without_place(program: &Program) -> &Program {
    match program {
        Program::At(_, inside) => without_place(inside),
        other => other,
    }
}

fn read_row(name: String, feed: Feed) -> InputRow {
    InputRow {
        name,
        ty: String::new(),
        control: Control::default(),
        feed,
        argument: None,
    }
}

/// A knob's control, from its settings as written: `min`, `max`, `step`, `label`, `unit`.
fn control_of(knob: &OutlineKnob) -> Control {
    let mut control = Control::default();
    for (name, setting) in &knob.settings {
        match (name.as_str(), setting) {
            ("min", Setting::Number(x)) => control.minimum = Some(*x as f32),
            ("max", Setting::Number(x)) => control.maximum = Some(*x as f32),
            ("step", Setting::Number(x)) => control.step = Some(*x as f32),
            ("label", Setting::Text(t)) => control.label = Some(t.clone()),
            ("unit", Setting::Text(t)) => control.unit = Some(t.clone()),
            _ => {}
        }
    }
    control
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

/// The type of a function as an arrow from its inside: `(Num, Num) -> Num -> Num`, when every
/// parameter and the result have a type.
fn arrow_of(inside: &EditorGraph) -> Option<String> {
    let result = inside.nodes.iter().find(|n| n.key == RESULT)?;
    let parts: Vec<&str> = inside
        .parameters
        .iter()
        .map(|(_, ty)| ty.as_str())
        .chain([result.ty.as_str()])
        .collect();
    if parts.iter().any(|p| p.is_empty()) {
        return None;
    }
    let parenthesised = |ty: &str| match ty.contains(", ") || ty.contains("->") {
        true => format!("({ty})"),
        false => ty.to_owned(),
    };
    let (last, before) = parts.split_last()?;
    let mut arrow: Vec<String> = before.iter().map(|p| parenthesised(p)).collect();
    arrow.push((*last).to_owned());
    Some(arrow.join(" -> "))
}

/// What a value of `type_of` is, from the atoms of the type.
pub fn kind_of(type_of: &Term) -> NodeKind {
    let words = alternatives(type_of);
    let word = match words.as_slice() {
        [] => return NodeKind::Nothing,
        [word] => word,
        _ => return NodeKind::Sum,
    };
    let number =
        |a: &Term| a.get::<BaseType<Number>>().is_some() || a.get::<Literal<Number>>().is_some();
    let function = |a: &Term| {
        a.get::<Closure>().is_some()
            || a.get::<Builtin>().is_some()
            || a.get::<FilterFunction>().is_some()
            || a.get::<Iterate>().is_some()
    };
    let labelled = |a: &Term| {
        a.get::<Boxed>()
            .and_then(|(_, content)| content.first())
            .is_some_and(|first| first.get::<Named>().is_some())
    };
    match word.as_slice() {
        [] => NodeKind::Other,
        atoms if atoms.iter().all(number) => NodeKind::Numbers { width: atoms.len() },
        [atom] if function(atom) => NodeKind::Function,
        [atom] if atom.get::<OpaqueType>().is_some() => NodeKind::Track,
        atoms if atoms.iter().all(labelled) => NodeKind::Record,
        _ => NodeKind::Other,
    }
}

/// The base type a type of one atom is.
fn opaque(type_of: &Term) -> Option<OpaqueType> {
    let words = alternatives(type_of);
    let [word] = words.as_slice() else {
        return None;
    };
    let [atom] = word.as_slice() else {
        return None;
    };
    atom.get::<OpaqueType>().map(|(t, ())| t.clone())
}

/// A module's declared type, as the surface writes it.
fn declared(ty: &Type) -> String {
    match ty {
        Type::Num(1) => "Num".into(),
        Type::Num(width) => format!("({})", vec!["Num"; *width].join(", ")),
        Type::Named(name) => name.clone(),
        Type::Function { parameter, result } => {
            format!("{} -> {}", declared(parameter), declared(result))
        }
    }
}

/// `text`, cut at `MAX_TEXT` characters.
pub fn shortened(text: &str) -> String {
    match text.char_indices().nth(MAX_TEXT) {
        Some((at, _)) => format!("{} ..", &text[..at]),
        None => text.to_owned(),
    }
}
