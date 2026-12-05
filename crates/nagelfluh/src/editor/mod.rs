//! The program as a node editor sees it: plain data built from the source's outline and the
//! checked program. Every definition, the provided result and every input label is a node,
//! keyed by name (`RESULT`, `given <label>`). A node's type is the checked type of its
//! definition, the program up to it run one level up, printed; its kind and what it can show
//! live come from what that type is, and the canvas style a module states for a type,
//! never from a name. A value that is one application of a name has a row per argument: a
//! builtin's from the module's declaration, another function's from its domain. Any other value
//! is one node with its text and a row per definition, parameter, input and knob it reads. A
//! function definition carries its inside as an inner graph. The check's findings sit on the
//! nodes they fall in. A probe is the program up to a definition, providing it, which
//! `compile_probe` compiles. Works on a program with findings, holes, and errors the parser
//! recovers from. Knows the parser's outline, the kernel's values and types, and the scene
//! compiler; nothing of a UI. Over 300 lines: one projection of a program into nodes, rows,
//! feeds and types, which share the scope of names and the program's prefixes.

pub mod canvas_style;
pub mod type_names;

use std::{cell::RefCell, sync::Arc};

use nagelfluh_module::{Control, Type};

use crate::{
    builtin::declared_parameters,
    canvas_style::{Preview, Style, Styles},
    host::Host,
    kernel::{
        BaseType, Boxed, Builtin, Closure, FindingKind, Identities, IntType, Iterate, Literal,
        Named, Number, OpaqueType, Program, Severity, Term, Text, alternatives, apply, base_type,
        cod, dom, evaluate, get, nothing, sum, tuple, unknowns, unknowns_in,
    },
    parse::{
        ArgumentForm, Call, Outline, OutlineDefinition, OutlineFunction, OutlineKnob, OutlineValue,
        Parsed, Setting, Span, Supply, SyntaxError, core_environment, evaluate_parsed, outline,
        parse_file_recovering, print, unknowns_of_givens,
    },
    residual::Stage,
    scene::{CompileError, Compiled, Source, compile},
    type_names::TypeNames,
};

/// The key of the provided result, and of a function's.
pub const RESULT: &str = "result";
/// The keys of input nodes start so: `given p`. A name cannot hold a space.
pub const GIVEN: &str = "given ";
/// The name of a hole that is neither an argument nor after a label.
const HOLE_NAME: &str = "_";
/// The name a probe's own inputs are bound to, numbered when the program defines it.
const PROBE_INPUTS: &str = "probe_inputs";
/// Longest text an expression row shows; a node shows its whole text.
pub const MAX_TEXT: usize = 28;
/// Longest staged form a node carries.
pub const MAX_STAGED: usize = 120;
/// Separates a node's key from the position of the argument an application is nested in:
/// `low/2` is the application written as argument 2 of `low`, `low/2/0` its argument 0's.
pub const NESTED: char = '/';

/// A graph of nodes: the program's, or a function definition's inside.
#[derive(Clone, Debug, Default)]
pub struct EditorGraph {
    pub nodes: Vec<EditorNode>,
    pub wires: Vec<EditorWire>,
    /// Keys of the nodes whose values leave this graph.
    pub outputs: Vec<String>,
    /// Inside a function: its parameters, by name and type, outermost first.
    pub parameters: Vec<(String, String)>,
    /// Keys of the nodes that are the program's inputs, one per label of its givens: the
    /// boundary the program is a function of.
    pub inputs: Vec<String>,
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
    /// An operator as written (`+`, `*`, `-`); none for a name applied or other form.
    pub symbol: Option<String>,
    pub inputs: Vec<InputRow>,
    /// The nodes and inputs its value reads anywhere inside, by key, in order, once each.
    pub reads: Vec<String>,
    /// The parameters of the enclosing function its value reads, outermost 0, once each.
    pub reads_parameters: Vec<usize>,
    /// The checked type, in surface syntax, each literal shown as its base type (`shown`).
    pub ty: String,
    pub kind: NodeKind,
    /// What a module says of how the node's type looks on a canvas.
    pub style: Option<Style>,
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
    /// The value on unknowns of the inputs (inside a function, of its parameters), printed and
    /// cut at `MAX_STAGED`: what is left to compute once the inputs are known.
    pub staged: String,
    /// For a record: its labels with their shown types.
    pub labels: Vec<(String, String)>,
    /// For a record: the labels the program reads of it (`a.mel`), in the order first read.
    pub outlets: Vec<String>,
    /// For an application of a sum of functions: each alternative. Empty for one.
    pub alternatives: Vec<Alternative>,
    /// The holes of a definition's value, in the order written; empty for any other node.
    pub holes: Vec<Hole>,
}

/// A hole of a definition's value: the parameter it is an argument for, the label written
/// before it, `WHOLE_HOLE` when it is the whole value, else `HOLE`; and the type expected,
/// when known.
#[derive(Clone, Debug, PartialEq)]
pub struct Hole {
    pub name: String,
    pub ty: String,
}

/// The name of the hole that is a definition's whole value.
pub const WHOLE_HOLE: &str = "value";

/// An alternative of a function that is a sum: its domain, and whether it takes the type of
/// the argument it is applied to.
#[derive(Clone, Debug, PartialEq)]
pub struct Alternative {
    pub domain: String,
    pub takes: bool,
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
    /// The application the argument is, as a node keyed `<node>/<position>` (see `NESTED`).
    pub nested: Option<Box<EditorNode>>,
    /// Where the argument is written.
    pub span: Option<Span>,
    /// The check's findings within the argument.
    pub findings: Vec<NodeFinding>,
    /// What the argument reads: the keys of the nodes and inputs, in order, once each.
    pub reads: Vec<String>,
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
    /// More than one alternative: how many.
    Sum {
        alternatives: usize,
    },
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
    let used: Vec<String> = outline.uses.iter().map(|used| used.name.clone()).collect();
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
        type_names: TypeNames::of(host, outline.uses.iter().map(|used| &used.name)),
        styles: Styles::of(host, &used),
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
        /// The input label the definition only reads (`p` of `open given (p: ..)`).
        input: Option<String>,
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

/// `scope` as a function nested in it sees it: the parameters of the functions around it are
/// names from outside, like their definitions; its own parameters take the positions.
fn outside(scope: &[Bound]) -> Vec<Bound> {
    let outer = |bound: &Bound| match bound {
        Bound::Parameter { name, .. } => Bound::Inner { name: name.clone() },
        other => other.clone(),
    };
    scope.iter().map(outer).collect()
}

impl Bound {
    fn name(&self) -> &str {
        match self {
            Bound::Top { name, .. } | Bound::Inner { name } | Bound::Parameter { name, .. } => name,
        }
    }

    /// What a row reading the name is fed by.
    fn feed(&self) -> Feed {
        match self {
            Bound::Top {
                input: Some(label), ..
            } => Feed::Node(format!("{GIVEN}{label}")),
            Bound::Top { name, .. } | Bound::Inner { name } => Feed::Node(name.clone()),
            Bound::Parameter { position, .. } => Feed::Parameter(*position),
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
    /// Its index among the top-level values; none inside a function.
    index: Option<usize>,
    /// Where it is written inside a function, when it is.
    inner: Option<Inner<'o>>,
}

/// Where a definition inside a function is written, for typing the parts of its value: the
/// function, defined as top-level value `index`, how many of its definitions come before, and
/// the program of the value.
#[derive(Clone, Copy)]
struct Inner<'l> {
    lambdas: &'l Lambdas,
    before: usize,
    value: &'l Program,
    index: usize,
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
    /// The names the used modules give to types.
    type_names: TypeNames,
    /// How the used modules say their types look on a canvas.
    styles: Styles,
}

impl Builder<'_> {
    /// A type as the editor shows it: by the name a used module gives it, else `shown`.
    fn shown(&self, type_of: &Term) -> String {
        shown_named(type_of, &self.type_names)
    }

    /// The graph of the whole program: inputs, definitions, result.
    fn program(&self, outline: &Outline) -> EditorGraph {
        let mut graph = EditorGraph::default();
        graph.nodes.extend(self.given_nodes());
        graph.inputs = graph.nodes.iter().map(|n| n.key.clone()).collect();
        let mut scope = Vec::new();
        for (position, definition) in outline.definitions.iter().enumerate() {
            let index = self.uses + position;
            let input = self.input_read(definition, &scope);
            if input.is_none() {
                let node = self.top_node(definition, index, &scope, &graph.nodes);
                graph.nodes.push(node);
            }
            scope.push(Bound::Top {
                name: definition.name.clone(),
                index,
                input,
            });
        }
        if let Some(provided) = &outline.provided {
            let written = Written {
                key: RESULT.into(),
                name_span: None,
                statement: provided.statement_span.clone(),
                value: &provided.value,
                type_of: self.top_type(self.chain.len()),
                index: Some(self.chain.len()),
                inner: None,
            };
            let mut node = self.node(&written, &scope);
            (node.staged, node.depends) =
                self.staged(self.chain.len(), top_level(&self.parsed.program).1);
            node.probe =
                Some(self.result_probe(outline, provided.statement_span.start, &provided.value));
            graph.nodes.push(node);
            graph.outputs.push(RESULT.into());
        }
        wire_up(&mut graph);
        graph
    }

    /// The node of a top-level definition, `index` among the top-level values; `before` are
    /// the nodes built before it.
    fn top_node(
        &self,
        definition: &OutlineDefinition,
        index: usize,
        scope: &[Bound],
        before: &[EditorNode],
    ) -> EditorNode {
        let type_of = self.top_type(index);
        let functions = only_functions(&type_of);
        let written = Written {
            key: definition.name.clone(),
            name_span: Some(definition.name_span.clone()),
            statement: definition.statement_span.clone(),
            value: &definition.value,
            type_of,
            index: Some(index),
            inner: None,
        };
        let mut node = self.node(&written, scope);
        (node.staged, node.depends) = self.staged(index + 1, Program::Variable(0));
        node.probe = Some(Probe {
            prefix: self.source[..definition.statement_span.end].to_owned(),
            name: definition.name.clone(),
        });
        if functions {
            node.depends = read_depends(&node, before);
        }
        node.inner = self.top_function(definition, index, scope, before);
        if let Some(arrow) = node.inner.as_ref().and_then(arrow_of) {
            node.ty = arrow;
        }
        node
    }

    /// The input label a definition only reads: a definition `name = given T;` bound as that
    /// input, or `record.label` of a definition whose value is a `given`.
    fn input_read(&self, definition: &OutlineDefinition, scope: &[Bound]) -> Option<String> {
        let is_named_given = self.parsed.givens.iter().any(|g| {
            g.span == definition.value.span && g.label.as_deref() == Some(definition.name.as_str())
        });
        if is_named_given {
            return Some(definition.name.clone());
        }
        let written = self.source[definition.value.span.clone()].trim();
        self.given_read(written, scope)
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
                let (kind, style, live) = self.classify(&type_of);
                EditorNode {
                    key: format!("{GIVEN}{label}"),
                    title: label.clone(),
                    callee: None,
                    symbol: None,
                    inputs: Vec::new(),
                    reads: Vec::new(),
                    reads_parameters: Vec::new(),
                    ty: self.shown(&type_of),
                    kind,
                    style,
                    depends: vec![label.clone()],
                    live,
                    text: None,
                    inner: None,
                    span: Some(given.span.clone()),
                    statement: None,
                    findings: Vec::new(),
                    probe: None,
                    staged: label.clone(),
                    labels: record_labels(&type_of, &self.type_names),
                    outlets: Vec::new(),
                    alternatives: Vec::new(),
                    holes: Vec::new(),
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

    /// `program` after the first `count` top-level values run on unknowns of the inputs:
    /// its value printed (its staged form), and the input labels it depends on, the labels of
    /// the unknowns of the givens the value holds.
    fn staged(&self, count: usize, program: Program) -> (String, Vec<String>) {
        let Some((givens, labels)) = &self.inputs else {
            return Default::default();
        };
        if !self.aligned {
            return Default::default();
        }
        let parsed = Parsed {
            program: self.prefix(count, program),
            ..self.parsed.clone()
        };
        let Some(value) = evaluate_parsed(&parsed, Supply::Values(givens))
            .ok()
            .and_then(|ran| ran.value)
        else {
            return Default::default();
        };
        let read = unknowns_in(&value);
        let mut depends: Vec<String> = Vec::new();
        for (identity, label) in labels {
            if read.contains(identity) && !depends.contains(label) {
                depends.push(label.clone());
            }
        }
        let printed = named_unknowns(&print(&value), labels);
        (cut(&printed, MAX_STAGED), depends)
    }

    /// The checked type of `program` after the first `count` top-level values.
    fn type_after(&self, count: usize, program: Program) -> Term {
        let parsed = Parsed {
            program: self.prefix(count, program),
            ..self.parsed.clone()
        };
        let checked = evaluate_parsed(&parsed, Supply::Types).ok();
        checked.and_then(|ran| ran.value).unwrap_or_else(nothing)
    }

    /// The part of top-level value `index` written at `span`, outside its binders.
    fn written_at(&self, index: usize, span: &Span) -> Option<Program> {
        let value = self.chain.get(index).filter(|_| self.aligned)?;
        found_at(value, span, &self.parsed).cloned()
    }

    /// The findings within `span`.
    fn findings_in(&self, span: &Span) -> Vec<NodeFinding> {
        let within = |f: &&NodeFinding| {
            f.span
                .as_ref()
                .is_some_and(|s| span.contains(&s.start) || s.start == span.start)
        };
        self.findings.iter().filter(within).cloned().collect()
    }

    /// A fresh unknown of `type_of`.
    fn unknown_of(&self, type_of: &Term) -> Option<Term> {
        unknowns(type_of, &mut self.identities.borrow_mut()).ok()
    }

    fn node(&self, written: &Written, scope: &[Bound]) -> EditorNode {
        let (kind, style, live) = self.classify(&written.type_of);
        let value = written.value;
        let (callee, inputs, text) = match &value.call {
            Some(call) => (
                Some(call.head.clone()),
                self.call_rows(call, scope, &written.key, written.index, written.inner),
                None,
            ),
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
        let alternatives = match (&value.call, written.index) {
            (Some(call), Some(index)) => self.alternatives(call, scope, index),
            _ => Vec::new(),
        };
        let mut reads = read_keys(&value.reads, scope);
        let givens = self.parsed.givens.iter().enumerate();
        for (position, given) in givens.filter(|(_, g)| value.span.contains(&g.span.start)) {
            let label = given.label.clone().unwrap_or_else(|| position.to_string());
            reads.push(format!("{GIVEN}{label}"));
        }
        let labels = record_labels(&written.type_of, &self.type_names);
        let outlets = match (labels.is_empty(), written.index) {
            (false, Some(_)) => self.outlets(&written.key, &labels),
            _ => Vec::new(),
        };
        let holes = self.holes(&value.span, &inputs, &written.type_of);
        EditorNode {
            key: written.key.clone(),
            title,
            callee,
            symbol: value.call.as_ref().and_then(|c| c.symbol.clone()),
            inputs,
            reads,
            reads_parameters: read_parameters(&value.reads, scope),
            ty: self.shown(&written.type_of),
            kind,
            style,
            depends: Vec::new(),
            live,
            text,
            inner: None,
            span: written.name_span.clone(),
            statement: Some(written.statement.clone()),
            findings: self.findings.iter().filter(within).cloned().collect(),
            probe: None,
            staged: String::new(),
            labels,
            outlets,
            alternatives,
            holes,
        }
    }

    /// The holes written in the value at `span`, whose rows are `rows`, of type `type_of`.
    fn holes(&self, span: &Span, rows: &[InputRow], type_of: &Term) -> Vec<Hole> {
        let within = self
            .outline
            .holes
            .iter()
            .filter(|h| span.contains(&h.start));
        let hole = |at: &Span| match at == span {
            true => Hole {
                name: WHOLE_HOLE.to_owned(),
                ty: if type_of.get::<crate::kernel::Hole>().is_some() {
                    String::new()
                } else {
                    self.shown(type_of)
                },
            },
            false => argument_hole(rows, at).unwrap_or_else(|| Hole {
                name: label_before(self.source, at.start)
                    .unwrap_or(HOLE_NAME)
                    .to_owned(),
                ty: String::new(),
            }),
        };
        within.map(hole).collect()
    }

    /// The node of an application nested in an argument, keyed `key`, in top-level value
    /// `index` when it is one: its rows, and its type, staged form and inputs from the part of
    /// the program written there.
    fn nested_node(
        &self,
        call: &Call,
        key: String,
        scope: &[Bound],
        index: Option<usize>,
        inner: Option<Inner>,
    ) -> EditorNode {
        let span = call_span(call);
        let written = index.and_then(|i| Some((i, self.written_at(i, &span)?)));
        let inside = inner.and_then(|inner| {
            let part = found_at(inner.value, &span, &self.parsed)?.clone();
            let body = after_definitions(inner.lambdas, inner.before, part);
            let (type_of, _, staged) = self.function_types(inner.lambdas, body, inner.index);
            Some((type_of, staged))
        });
        let (type_of, (staged, depends)) = match (&written, inside) {
            (Some((i, p)), _) => (self.type_after(*i, p.clone()), self.staged(*i, p.clone())),
            (None, Some((type_of, staged))) => (type_of, (staged, Vec::new())),
            (None, None) => (nothing(), Default::default()),
        };
        let (kind, style, live) = self.classify(&type_of);
        let inputs = self.call_rows(call, scope, &key, index, inner);
        EditorNode {
            title: call.symbol.clone().unwrap_or_else(|| call.head.clone()),
            callee: Some(call.head.clone()),
            symbol: call.symbol.clone(),
            reads: reads_of_rows(&inputs),
            reads_parameters: parameters_of_rows(&inputs),
            inputs,
            ty: self.shown(&type_of),
            kind,
            style,
            depends,
            live,
            text: None,
            inner: None,
            span: Some(span.clone()),
            statement: Some(span.clone()),
            findings: self.findings_in(&span),
            probe: None,
            staged,
            labels: record_labels(&type_of, &self.type_names),
            outlets: Vec::new(),
            alternatives: index.map_or_else(Vec::new, |i| self.alternatives(call, scope, i)),
            holes: Vec::new(),
            key,
        }
    }

    /// The alternatives of a call's function when it is a sum, each lit when it takes the type
    /// of the first argument, in top-level value `index`.
    fn alternatives(&self, call: &Call, scope: &[Bound], index: usize) -> Vec<Alternative> {
        let Some(function) = self.head_value(&call.head, scope) else {
            return Vec::new();
        };
        let words = alternatives(&function);
        if words.len() < 2 {
            return Vec::new();
        }
        let applied = self.written_at(index, &call_span(call));
        let argument = applied.as_ref().and_then(first_argument);
        let argument_type = argument.map(|a| self.type_after(index, a.clone()));
        words
            .iter()
            .filter_map(|word| tuple(word).ok())
            .map(|alternative| {
                let domain = dom(&alternative).map_or(String::new(), |d| self.shown(&d));
                let argument = argument_type.as_ref().and_then(|t| self.unknown_of(t));
                let takes = argument.is_some_and(|a| {
                    apply(&alternative, &a).is_ok_and(|r| !alternatives(&r).is_empty())
                });
                Alternative { domain, takes }
            })
            .collect()
    }

    /// The labels among `labels` the source reads of the record `key`, `key.label`, in order,
    /// once each.
    fn outlets(&self, key: &str, labels: &[(String, String)]) -> Vec<String> {
        let identifier = |c: char| c.is_alphanumeric() || c == '_';
        let mut outlets: Vec<String> = Vec::new();
        for (at, _) in self.source.match_indices(&format!("{key}.")) {
            let before = self.source[..at].chars().next_back();
            if before.is_some_and(|c| identifier(c) || c == '.') {
                continue;
            }
            let rest = &self.source[at + key.len() + 1..];
            let label: String = rest.chars().take_while(|c| identifier(*c)).collect();
            if labels.iter().any(|(l, _)| *l == label) && !outlets.contains(&label) {
                outlets.push(label);
            }
        }
        outlets
    }

    /// Kind, canvas style and what can be shown live, from a type.
    fn classify(&self, type_of: &Term) -> (NodeKind, Option<Style>, Live) {
        let kind = kind_of(type_of);
        let style = self.styles.style(type_of).cloned();
        let preview = style.as_ref().and_then(|style| style.preview);
        let live = match (kind, preview) {
            (NodeKind::Numbers { .. }, _) => Live::Frame,
            (_, Some(Preview::Curve)) => Live::Curve,
            _ => Live::Nothing,
        };
        (kind, style, live)
    }

    /// A row per argument of an application of the node `key`, in top-level value `index`
    /// when it is one; a row per label for one argument that is a record written out (a module
    /// applied to the record of its givens).
    fn call_rows(
        &self,
        call: &Call,
        scope: &[Bound],
        key: &str,
        index: Option<usize>,
        inner: Option<Inner>,
    ) -> Vec<InputRow> {
        if let [argument] = call.arguments.as_slice()
            && !argument.fields.is_empty()
        {
            return argument
                .fields
                .iter()
                .map(|(label, field)| InputRow {
                    findings: self.findings_in(&field.span),
                    nested: None,
                    span: Some(field.span.clone()),
                    reads: read_keys(&field.reads, scope),
                    ..read_row(label.clone(), self.feed(&field.form, &field.span, scope))
                })
                .collect();
        }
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
                let nested = argument.call.as_ref().map(|nested| {
                    let key = format!("{key}{NESTED}{position}");
                    Box::new(self.nested_node(nested, key, scope, index, inner))
                });
                InputRow {
                    name,
                    ty,
                    control,
                    feed: self.feed(&argument.form, &argument.span, scope),
                    argument: Some(position),
                    nested,
                    span: Some(argument.span.clone()),
                    findings: self.findings_in(&argument.span),
                    reads: read_keys(&argument.reads, scope),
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

    /// The names of the parameters of a function the file defines at the top level, or a
    /// module file it uses defines under the member's name (`sdf.sphere`).
    fn parameter_names(&self, head: &str) -> Vec<String> {
        let names_in = |outline: &Outline, name: &str| {
            let found = outline.definitions.iter().find(|d| d.name == name);
            found.and_then(|d| d.value.function.as_ref()).map(|f| {
                f.parameters
                    .iter()
                    .map(|p| p.name.clone())
                    .collect::<Vec<_>>()
            })
        };
        if let Some(names) = names_in(self.outline, head) {
            return names;
        }
        let Some((module, member)) = head.split_once('.') else {
            return Vec::new();
        };
        let used = self.outline.uses.iter().any(|u| u.name == module);
        let source = used.then(|| self.host.source_of(module)).flatten();
        source
            .and_then(|source| names_in(&outline(&source), member))
            .unwrap_or_default()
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
                Some(bound) => bound.feed(),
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
            let Some(bound) = scope.iter().rev().find(|b| b.name() == name) else {
                continue;
            };
            let feed = bound.feed();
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
                nested: None,
                span: Some(knob.span.clone()),
                findings: Vec::new(),
                reads: Vec::new(),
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
        outer: &[EditorNode],
    ) -> Option<EditorGraph> {
        let function = definition.value.function.as_ref()?;
        let value = (self.aligned && index < self.chain.len()).then(|| self.chain[index].clone());
        let mut inside = self.inside(function, value.as_deref(), index, scope, &[]);
        inner_depends(&mut inside, outer);
        Some(inside)
    }

    /// The inside of `function`, whose program is `program` when known, defined as top-level
    /// value `index` (possibly inside `enclosing` outer functions): its parameters as boundaries,
    /// its definitions and its result as nodes.
    fn inside(
        &self,
        function: &OutlineFunction,
        program: Option<&Program>,
        index: usize,
        scope: &[Bound],
        enclosing: &[Enclosing<'_>],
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
                .map(|l| self.inner_types(enclosing, l, Some(position), index));
            let (type_of, domains, staged) =
                types.unwrap_or_else(|| (nothing(), Vec::new(), String::new()));
            parameter_types = domains;
            let written = Written {
                key: definition.name.clone(),
                name_span: Some(definition.name_span.clone()),
                statement: definition.statement_span.clone(),
                value: &definition.value,
                type_of,
                index: None,
                inner: lambdas.as_ref().and_then(|lambdas| {
                    Some(Inner {
                        lambdas,
                        before: position,
                        value: lambdas.definitions.get(position)?,
                        index,
                    })
                }),
            };
            let mut node = self.node(&written, &scope);
            node.staged = staged;
            if let Some(nested) = &definition.value.function {
                let (nested_program, nested_enclosing) = match &lambdas {
                    Some(l) => {
                        let mut next = enclosing.to_vec();
                        next.push(Enclosing {
                            lambdas: l,
                            before: position,
                        });
                        (l.definitions.get(position).map(Arc::as_ref), next)
                    }
                    None => (None, Vec::new()),
                };
                node.inner = Some(self.inside(
                    nested,
                    nested_program,
                    index,
                    &outside(&scope),
                    &nested_enclosing,
                ));
                if let Some(arrow) = node.inner.as_ref().and_then(arrow_of) {
                    node.ty = arrow;
                }
            }
            graph.nodes.push(node);
            scope.push(Bound::Inner {
                name: definition.name.clone(),
            });
        }
        let types = lambdas
            .as_ref()
            .map(|l| self.inner_types(enclosing, l, None, index));
        let (type_of, domains, staged) =
            types.unwrap_or_else(|| (nothing(), Vec::new(), String::new()));
        if !domains.is_empty() {
            parameter_types = domains;
        }
        let written = Written {
            key: RESULT.into(),
            name_span: None,
            statement: function.result.span.clone(),
            value: &function.result,
            type_of,
            index: None,
            inner: lambdas.as_ref().map(|lambdas| Inner {
                lambdas,
                before: lambdas.definitions.len(),
                value: result_of(&lambdas.body),
                index,
            }),
        };
        let mut node = self.node(&written, &scope);
        node.staged = staged;
        graph.nodes.push(node);
        graph.outputs.push(RESULT.into());
        graph.parameters = function
            .parameters
            .iter()
            .enumerate()
            .map(|(position, p)| {
                let ty = parameter_types.get(position);
                let ty = ty.map_or(String::new(), |ty| self.shown(ty));
                (p.name.clone(), ty)
            })
            .collect();
        wire_up(&mut graph);
        graph
    }

    /// The checked type of inner definition `position` (the result for `None`) of the
    /// function `lambdas` defined as top-level value `index` inside `enclosing` functions.
    fn inner_types(
        &self,
        enclosing: &[Enclosing<'_>],
        lambdas: &Lambdas,
        position: Option<usize>,
        index: usize,
    ) -> (Term, Vec<Term>, String) {
        let body = match position {
            Some(position) => after_definitions(lambdas, position + 1, Program::Variable(0)),
            None => lambdas.body.clone(),
        };
        self.function_types_in(enclosing, lambdas, body, index)
    }

    /// The checked type of `body` as the innermost body of the function `lambdas`, defined as
    /// top-level value `index`; its parameters' types; and its value on an unknown of every
    /// domain, printed.
    fn function_types(
        &self,
        lambdas: &Lambdas,
        body: Program,
        index: usize,
    ) -> (Term, Vec<Term>, String) {
        self.function_types_in(&[], lambdas, body, index)
    }

    fn function_types_in(
        &self,
        enclosing: &[Enclosing<'_>],
        lambdas: &Lambdas,
        body: Program,
        index: usize,
    ) -> (Term, Vec<Term>, String) {
        let mut cut = lambdas
            .domains
            .iter()
            .rev()
            .fold(body, |body, domain| Program::Lambda {
                domain: domain.clone(),
                body: Arc::new(body),
            });
        for outer in enclosing.iter().rev() {
            let wrapped = after_definitions(outer.lambdas, outer.before, cut);
            cut = outer
                .lambdas
                .domains
                .iter()
                .rev()
                .fold(wrapped, |body, domain| Program::Lambda {
                    domain: domain.clone(),
                    body: Arc::new(body),
                });
        }
        let outer_count: usize = enclosing.iter().map(|e| e.lambdas.domains.len()).sum();
        let total = outer_count + lambdas.domains.len();
        let mut domains = Vec::new();
        let Some(mut function) = self.on_unknowns(index, cut) else {
            return (nothing(), domains, String::new());
        };
        for step in 0..total.saturating_sub(1) {
            let Some(next) = dom(&function).ok().and_then(|d| {
                let argument = self.unknown_of(&d).unwrap_or_else(|| d.clone());
                if step >= outer_count {
                    domains.push(d);
                }
                apply(&function, &argument).ok()
            }) else {
                return (nothing(), domains, String::new());
            };
            function = next;
        }
        let last = dom(&function).ok();
        let value = last.as_ref().and_then(|d| {
            let argument = self.unknown_of(d).unwrap_or_else(|| d.clone());
            apply(&function, &argument).ok()
        });
        domains.extend(last);
        let staged = value.map_or(String::new(), |v| self::cut(&print(&v), MAX_STAGED));
        (
            cod(&function).unwrap_or_else(|_| nothing()),
            domains,
            staged,
        )
    }
}

/// An outer function enclosing a nested function being typed.
#[derive(Clone, Copy)]
struct Enclosing<'a> {
    lambdas: &'a Lambdas,
    before: usize,
}

/// The input labels each node of a function's inside depends on: those of the outer nodes and
/// inputs its rows read, and of the inner nodes before it; its parameters are not inputs.
fn inner_depends(inside: &mut EditorGraph, outer: &[EditorNode]) {
    for at in 0..inside.nodes.len() {
        let mut depends: Vec<String> = Vec::new();
        for key in &inside.nodes[at].reads {
            let read = inside.nodes[..at]
                .iter()
                .chain(outer)
                .find(|n| &n.key == key);
            let labels = match (read, key.strip_prefix(GIVEN)) {
                (Some(node), _) => node.depends.clone(),
                (None, Some(label)) => vec![label.to_owned()],
                (None, None) => Vec::new(),
            };
            for label in labels {
                if !depends.contains(&label) {
                    depends.push(label);
                }
            }
        }
        inside.nodes[at].depends = depends;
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

/// `printed` with each unknown of an input, `?7`, written as its label, `p.1` for a part of a
/// label with several.
fn named_unknowns(printed: &str, labels: &[(u64, String)]) -> String {
    let name = |identity: u64| {
        let (_, label) = labels.iter().find(|(i, _)| *i == identity)?;
        let parts: Vec<u64> = labels
            .iter()
            .filter(|(_, l)| l == label)
            .map(|(i, _)| *i)
            .collect();
        Some(match parts.as_slice() {
            [_] => label.clone(),
            _ => format!("{label}.{}", parts.iter().position(|i| *i == identity)?),
        })
    };
    let mut named = String::with_capacity(printed.len());
    let mut rest = printed;
    while let Some(at) = rest.find('?') {
        named.push_str(&rest[..at]);
        let digits = rest[at + 1..]
            .chars()
            .take_while(char::is_ascii_digit)
            .count();
        let identity = rest[at + 1..at + 1 + digits].parse().ok();
        match identity.and_then(name) {
            Some(label) => named.push_str(&label),
            None => named.push_str(&rest[at..at + 1 + digits]),
        }
        rest = &rest[at + 1 + digits..];
    }
    named.push_str(rest);
    named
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

/// `shown`, a type that `names` names exactly by that name.
fn shown_named(type_of: &Term, names: &TypeNames) -> String {
    let widened = widened(type_of);
    match names.name(&widened) {
        Some(name) => name.to_owned(),
        None => print(&widened),
    }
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

/// `part` after the first `before` definitions of the innermost body of `lambdas`: what a part
/// of the next definition's value is, in the scope it is written in.
fn after_definitions(lambdas: &Lambdas, before: usize, part: Program) -> Program {
    let definitions = lambdas.definitions.iter().take(before);
    definitions.rev().fold(part, |body, value| Program::Define {
        value: value.clone(),
        body: Arc::new(body),
    })
}

/// What a body gives, after its definitions.
fn result_of(body: &Program) -> &Program {
    let mut at = body;
    while let Program::Define { body, .. } = at {
        at = body;
    }
    at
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
        nested: None,
        span: None,
        findings: Vec::new(),
        reads: Vec::new(),
    }
}

/// Whether every alternative of a type is a function: a value whose stage is that of what it
/// reads, not of the inputs its closures hold.
fn only_functions(type_of: &Term) -> bool {
    let words = alternatives(type_of);
    !words.is_empty()
        && words.iter().all(|word| {
            let one = tuple(word).unwrap_or_else(|_| nothing());
            kind_of(&one) == NodeKind::Function
        })
}

/// The inputs a node depends on through what its rows read: the inputs themselves and the
/// nodes in `before`.
fn read_depends(node: &EditorNode, before: &[EditorNode]) -> Vec<String> {
    let mut depends: Vec<String> = Vec::new();
    let keys = node.inputs.iter().flat_map(|row| {
        let fed = match &row.feed {
            Feed::Node(key) => Some(key.clone()),
            _ => None,
        };
        fed.into_iter().chain(row.reads.iter().cloned())
    });
    for key in keys {
        let labels = match (
            before.iter().find(|n| n.key == key),
            key.strip_prefix(GIVEN),
        ) {
            (Some(read), _) => read.depends.clone(),
            (None, Some(label)) => vec![label.to_owned()],
            (None, None) => Vec::new(),
        };
        for label in labels {
            if !depends.contains(&label) {
                depends.push(label);
            }
        }
    }
    depends
}

/// The keys of what `names` read in `scope`: nodes and inputs, once each; parameters are none.
fn read_keys(names: &[String], scope: &[Bound]) -> Vec<String> {
    let mut keys: Vec<String> = Vec::new();
    for name in names {
        let bound = scope.iter().rev().find(|b| b.name() == name);
        if let Some(Feed::Node(key)) = bound.map(Bound::feed)
            && !keys.contains(&key)
        {
            keys.push(key);
        }
    }
    keys
}

/// The parameters among `names` as `scope` binds them, in order, once each.
fn read_parameters(names: &[String], scope: &[Bound]) -> Vec<usize> {
    let mut parameters: Vec<usize> = Vec::new();
    for name in names {
        let bound = scope.iter().rev().find(|b| b.name() == name);
        if let Some(Feed::Parameter(position)) = bound.map(Bound::feed)
            && !parameters.contains(&position)
        {
            parameters.push(position);
        }
    }
    parameters
}

/// The parameters `rows` read, through the applications nested in them, once each.
fn parameters_of_rows(rows: &[InputRow]) -> Vec<usize> {
    let mut parameters: Vec<usize> = Vec::new();
    for row in rows {
        let fed = match &row.feed {
            Feed::Parameter(position) => Some(*position),
            _ => None,
        };
        let nested = row
            .nested
            .iter()
            .flat_map(|node| node.reads_parameters.clone());
        for position in fed.into_iter().chain(nested) {
            if !parameters.contains(&position) {
                parameters.push(position);
            }
        }
    }
    parameters
}

/// The labels of a record type with their shown types, those of its first alternative.
fn record_labels(type_of: &Term, names: &TypeNames) -> Vec<(String, String)> {
    crate::host::labels(type_of)
        .into_iter()
        .map(|label| {
            let ty = get(type_of, &label).map_or(String::new(), |t| shown_named(&t, names));
            (label, ty)
        })
        .collect()
}

/// The part of `program` written at `span`, outside its binders.
fn found_at<'p>(program: &'p Program, span: &Span, parsed: &Parsed) -> Option<&'p Program> {
    let first = |parts: &'p [Program]| parts.iter().find_map(|p| found_at(p, span, parsed));
    match program {
        Program::At(place, inside) => match parsed.span(*place).as_ref() == Some(span) {
            true => Some(program),
            false => found_at(inside, span, parsed),
        },
        Program::Tuple(parts) | Program::Sum(parts) => first(parts),
        Program::Boxed(inside)
        | Program::Lift(inside)
        | Program::Project(inside, _)
        | Program::Get(inside, _)
        | Program::GetAt(inside, _, _)
        | Program::Field {
            content: inside, ..
        } => found_at(inside, span, parsed),
        Program::Apply(a, b)
        | Program::Ascribe {
            term: a,
            type_of: b,
        } => found_at(a, span, parsed).or_else(|| found_at(b, span, parsed)),
        Program::Variable(_)
        | Program::Constant(_)
        | Program::Define { .. }
        | Program::Lambda { .. } => None,
    }
}

/// Where the program places a call.
fn call_span(call: &Call) -> Span {
    call.span.clone()
}

/// The first argument of an application `f a b`, `a`.
fn first_argument(program: &Program) -> Option<&Program> {
    match without_place(program) {
        Program::Apply(function, argument) => match without_place(function) {
            Program::Apply(..) => first_argument(function),
            _ => Some(argument),
        },
        _ => None,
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
            let fed = match &row.feed {
                Feed::Node(from) => Some(from),
                _ => None,
            };
            for from in fed.into_iter().chain(&row.reads) {
                let wire = EditorWire {
                    from: from.clone(),
                    to: node.key.clone(),
                    input,
                };
                if !wires.contains(&wire) {
                    wires.push(wire);
                }
            }
        }
    }
    graph.wires = wires;
}

/// The keys `rows` read, through the applications nested in them, in order, once each.
fn reads_of_rows(rows: &[InputRow]) -> Vec<String> {
    let mut keys: Vec<String> = Vec::new();
    for row in rows {
        let fed = match &row.feed {
            Feed::Node(key) => Some(key.clone()),
            _ => None,
        };
        let nested = row
            .nested
            .iter()
            .flat_map(|node| node.reads.iter().cloned());
        for key in fed
            .into_iter()
            .chain(row.reads.iter().cloned())
            .chain(nested)
        {
            if !keys.contains(&key) {
                keys.push(key);
            }
        }
    }
    keys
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
        _ => {
            return NodeKind::Sum {
                alternatives: words.len(),
            };
        }
    };
    let number = |a: &Term| {
        a.get::<BaseType<Number>>().is_some()
            || a.get::<IntType>().is_some()
            || a.get::<Literal<Number>>().is_some()
    };
    let function = |a: &Term| {
        a.get::<Closure>().is_some() || a.get::<Builtin>().is_some() || a.get::<Iterate>().is_some()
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

/// A module's declared type, as the surface writes it.
pub fn declared(ty: &Type) -> String {
    match ty {
        Type::Num(1) => "Num".into(),
        Type::Num(width) => format!("({})", vec!["Num"; *width].join(", ")),
        Type::Named(name) => name.clone(),
        Type::Function { parameter, result } => {
            format!("{} -> {}", declared(parameter), declared(result))
        }
    }
}

/// The hole at `at` as an argument of the rows `rows` or of an application nested in them.
fn argument_hole(rows: &[InputRow], at: &Span) -> Option<Hole> {
    rows.iter().find_map(|row| match (&row.nested, &row.feed) {
        (Some(nested), _) => argument_hole(&nested.inputs, at),
        (None, Feed::Missing) if row.span.as_ref() == Some(at) => Some(Hole {
            name: row.name.clone(),
            ty: row.ty.clone(),
        }),
        (None, _) => None,
    })
}

/// The label written right before `at` in `source`, as in `(camera: _)`.
fn label_before(source: &str, at: usize) -> Option<&str> {
    let before = source[..at].trim_end().strip_suffix(':')?;
    if before.ends_with(':') {
        return None;
    }
    let before = before.trim_end();
    let start = before
        .rfind(|c: char| !(c.is_alphanumeric() || c == '_'))
        .map_or(0, |i| i + 1);
    let label = &before[start..];
    (!label.is_empty()).then_some(label)
}

/// `text`, cut at `MAX_TEXT` characters.
pub fn shortened(text: &str) -> String {
    cut(text, MAX_TEXT)
}

/// `text`, cut at `most` characters.
fn cut(text: &str, most: usize) -> String {
    match text.char_indices().nth(most) {
        Some((at, _)) => format!("{} ..", &text[..at]),
        None => text.to_owned(),
    }
}
