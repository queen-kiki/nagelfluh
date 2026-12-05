//! A scene from source text: parse, check, run on unknowns of its givens, and lower its value,
//! one number, to a residual program. Where the numbers of each input come from, and at which
//! stage they are known, is the caller's description (`Source`), not the language's; an input
//! of a base type the language cannot look into is a whole-track value, which the caller binds
//! at the track stage. The one entry point for a caller. Over 300 lines: compile, its errors and
//! the binding of inputs belong together.

use std::{collections::HashMap, sync::Arc};

use nagelfluh_module::{GivenStage, Kind, Module, Type};

use crate::{
    eval::{
        self, Features, Frame, Givens, Inputs, Tables, TrackError, TrackInputs, TrackMemo, Values,
    },
    host::Host,
    kernel::{
        Finding, FindingKind, Identities, OpaqueType, Program, Ran, Severity, Term, Unknown,
        alternatives, get, num_type, numbers_of,
    },
    parse::{
        Environment, Given, Parsed, Span, Supply, SupplyError, SyntaxError, core_environment,
        evaluate_parsed, parse_file, render_errors, render_findings, unknowns_of_givens,
    },
    residual::{Bound, Input, LowerError, Parameter, Residual, Stage, lower},
    value::{Value, View},
    wgsl::Functions,
};

/// Where the numbers of an input label come from: the caller's name of them, how many there
/// are, and the stage they are known at. An input of a base type is one value (`width` 1), at
/// the track stage.
#[derive(Clone, Debug, PartialEq)]
pub struct Source {
    pub label: String,
    /// A parameter of the WGSL function for a pixel source; the key of the host's values else.
    pub name: String,
    pub width: usize,
    pub stage: Stage,
}

/// The sources of a module's givens of numbers and of base types: per pixel, per frame or per
/// track as declared.
pub fn sources_of(module: &Module) -> Vec<Source> {
    let mut sources = Vec::new();
    for declaration in &module.declarations {
        let Kind::Given(given) = &declaration.kind else {
            continue;
        };
        let width = match given.ty {
            Type::Num(width) => width,
            Type::Named(_) => 1,
            Type::Function { .. } => continue,
        };
        let (name, stage) = match &given.stage {
            GivenStage::Pixel { wgsl } => (wgsl.clone(), Stage::Pixel),
            GivenStage::Frame => (declaration.name.clone(), Stage::Frame),
            GivenStage::Track => (declaration.name.clone(), Stage::Track),
        };
        sources.push(Source {
            label: declaration.name.clone(),
            name,
            width,
            stage,
        });
    }
    sources
}

#[derive(Debug, Clone, thiserror::Error)]
pub enum CompileError {
    #[error("{}", .0.first().map_or("syntax error".to_owned(), ToString::to_string))]
    Syntax(Vec<SyntaxError>),
    #[error(transparent)]
    Supply(#[from] SupplyError),
    /// The check, or the run on unknowns, found errors; all its findings.
    #[error("{} errors", .findings.iter().filter(|f| f.severity() == Severity::Error).count())]
    Check {
        parsed: Box<Parsed>,
        findings: Vec<Finding>,
    },
    /// The program has holes: it is checked, not lowered. All its findings.
    #[error("{}", not_connected(.holes.len()))]
    Open {
        holes: Vec<OpenHole>,
        parsed: Box<Parsed>,
        findings: Vec<Finding>,
    },
    #[error("input {found} is not a label over numbers or a base type")]
    InputShape { found: String },
    #[error("input without a label")]
    Unlabelled { span: Span },
    #[error("no source for input {label}")]
    NoSource { label: String },
    #[error("input {label} has {found} numbers, its source {source_width}")]
    InputWidth {
        label: String,
        found: usize,
        source_width: usize,
    },
    #[error("input {label} has a constant source")]
    ConstantSource { label: String },
    #[error("input {label} is a whole-track value, its source not at the track stage")]
    HandleStage { label: String },
    #[error("value is not one number: {found}")]
    NotOneNumber { found: String },
    #[error(transparent)]
    Lower(#[from] LowerError),
}

impl CompileError {
    /// The error as text for a terminal, drawn under the source where it has places.
    pub fn render(&self, source: &str) -> String {
        match self {
            CompileError::Syntax(errors) => render_errors(source, errors),
            CompileError::Check { parsed, findings }
            | CompileError::Open {
                parsed, findings, ..
            } => render_findings(source, parsed, findings),
            other => other.to_string(),
        }
    }
}

/// A hole of a program: where it is written, and the types the check expects of it, as printed.
#[derive(Debug, Clone, PartialEq)]
pub struct OpenHole {
    pub span: Span,
    pub expected: Vec<String>,
}

/// A compiled scene, and the warnings and notes of its check.
#[derive(Debug, Clone)]
pub struct Compiled {
    pub residual: Residual,
    pub parsed: Parsed,
    pub findings: Vec<Finding>,
}

/// Parses `source` with the modules of `host`, checks it (a program with holes stops here,
/// `CompileError::Open`), runs it on unknowns of its givens bound to `sources` by label, and
/// lowers its value, which must be one number or one value of a base type a constant computes.
pub fn compile(source: &str, sources: &[Source], host: &Host) -> Result<Compiled, CompileError> {
    compile_in(source, &core_environment(), sources, host)
}

/// `compile` with `environment` in place of the core's.
pub fn compile_in(
    source: &str,
    environment: &Environment,
    sources: &[Source],
    host: &Host,
) -> Result<Compiled, CompileError> {
    let parsed = parse_file(source, environment, host).map_err(CompileError::Syntax)?;
    let checked = evaluate_parsed(&parsed, Supply::Types)?;
    if !parsed.holes.is_empty() {
        return Err(open(parsed, checked.findings));
    }
    let findings = without_errors(&parsed, checked.findings)?;
    let givens = unknowns_of_givens(&parsed, &mut Identities::new())?;
    let inputs = bind(&parsed.givens, &givens, sources)?;
    let (ran, named) = run_named(&parsed, source, &givens)?;
    let value = one_number(&parsed, ran)?;
    let lowered = lower(&value, &inputs, &named)?;
    let parameters = sources
        .iter()
        .filter(|s| s.stage == Stage::Pixel)
        .map(|s| Parameter {
            name: s.name.clone(),
            width: s.width,
        })
        .collect();
    let residual = Residual {
        program: lowered.program,
        parameters,
        signals: lowered.signals,
        knobs: lowered.knobs,
        handles: lowered.handles,
        names: lowered.names,
    };
    Ok(Compiled {
        residual,
        parsed,
        findings,
    })
}

/// Values of top-level definitions, by name.
type Named = Vec<(Arc<str>, Value)>;

/// The label of the result in the record `run_named` runs; no definition can have it.
const RESULT_LABEL: &str = "#result";

/// The run of the program on `givens`, and each top-level definition's value by its name, from
/// one run of the program providing a record of its result and its definitions, so a
/// definition's value is the very term the result holds. Without names when the source's
/// definitions do not line up with the program's or that run finds errors.
fn run_named(parsed: &Parsed, source: &str, givens: &[Term]) -> Result<(Ran, Named), CompileError> {
    let plain = || evaluate_parsed(parsed, Supply::Values(givens)).map_err(CompileError::from);
    let outline = crate::parse::outline(source);
    let mut chain = 0;
    let mut at = &parsed.program;
    while let Program::Define { body, .. } = at {
        chain += 1;
        at = body;
    }
    let uses = outline.uses.len();
    if chain != uses + outline.definitions.len() {
        return Ok((plain()?, Vec::new()));
    }
    let label = |position: usize| -> Arc<str> { format!("#{position}").into() };
    let field = |name: Arc<str>, content: Program| Program::Field {
        name,
        content: Arc::new(content),
        unlevelled: 0,
    };
    let mut fields = vec![field(RESULT_LABEL.into(), at.clone())];
    fields.extend((0..outline.definitions.len()).map(|position| {
        let variable = chain - 1 - (uses + position);
        field(label(position), Program::Variable(variable))
    }));
    let program = replace_body(&parsed.program, Program::Tuple(fields));
    let recorded = Parsed {
        program,
        ..parsed.clone()
    };
    let ran = evaluate_parsed(&recorded, Supply::Values(givens))?;
    let failed = ran.findings.iter().any(|f| f.severity() == Severity::Error);
    let Some(record) = ran.value.as_ref().filter(|_| !failed) else {
        return Ok((plain()?, Vec::new()));
    };
    let Ok(result) = get(record, RESULT_LABEL) else {
        return Ok((plain()?, Vec::new()));
    };
    let named = outline
        .definitions
        .iter()
        .enumerate()
        .filter_map(|(position, definition)| {
            let value = get(record, &label(position)).ok()?;
            Some((Arc::from(definition.name.as_str()), Value::new(value)))
        })
        .collect();
    Ok((
        Ran {
            value: Some(result),
            findings: ran.findings,
        },
        named,
    ))
}

/// `program`, a chain of definitions, with `body` after them.
fn replace_body(program: &Program, body: Program) -> Program {
    match program {
        Program::Define { value, body: rest } => Program::Define {
            value: value.clone(),
            body: Arc::new(replace_body(rest, body)),
        },
        _ => body,
    }
}

/// The open error of a program with holes: each hole with what the check expects of it.
fn open(parsed: Parsed, findings: Vec<Finding>) -> CompileError {
    let holes = parsed
        .holes
        .iter()
        .map(|&place| OpenHole {
            span: parsed.span(place).unwrap_or_default(),
            expected: findings
                .iter()
                .filter(|f| f.place == Some(place))
                .filter_map(|f| match &f.kind {
                    FindingKind::HoleExpects { expected } => Some(expected.to_string()),
                    _ => None,
                })
                .collect(),
        })
        .collect();
    CompileError::Open {
        holes,
        parsed: Box::new(parsed),
        findings,
    }
}

/// The findings, when none is an error.
fn without_errors(parsed: &Parsed, findings: Vec<Finding>) -> Result<Vec<Finding>, CompileError> {
    if findings.iter().any(|f| f.severity() == Severity::Error) {
        return Err(CompileError::Check {
            parsed: Box::new(parsed.clone()),
            findings,
        });
    }
    Ok(findings)
}

/// Each unknown of the inputs, bound to its label's source. An input is unknown numbers, a
/// record of them (its numbers in the order written, through records inside it), or one unknown
/// value of a base type.
fn bind(
    inputs: &[Given],
    values: &[Term],
    sources: &[Source],
) -> Result<HashMap<u64, Bound>, CompileError> {
    let mut bound = HashMap::new();
    for (input, value) in inputs.iter().zip(values) {
        let label = input
            .label
            .as_deref()
            .ok_or_else(|| CompileError::Unlabelled {
                span: input.span.clone(),
            })?;
        let atoms = || alternatives(value).into_iter().flatten().collect();
        let numbers: Vec<Term> = numbers_of(value).unwrap_or_else(atoms);
        bind_label(label, &numbers, sources, &mut bound)?;
    }
    Ok(bound)
}

fn bind_label(
    label: &str,
    numbers: &[Term],
    sources: &[Source],
    inputs: &mut HashMap<u64, Bound>,
) -> Result<(), CompileError> {
    let source =
        sources
            .iter()
            .find(|s| s.label == label)
            .ok_or_else(|| CompileError::NoSource {
                label: label.to_owned(),
            })?;
    if source.width != numbers.len() {
        return Err(CompileError::InputWidth {
            label: label.to_owned(),
            found: numbers.len(),
            source_width: source.width,
        });
    }
    if source.stage == Stage::Constant {
        return Err(CompileError::ConstantSource {
            label: label.to_owned(),
        });
    }
    for (component, number) in numbers.iter().enumerate() {
        let shape = || CompileError::InputShape {
            found: number.to_string(),
        };
        let (unknown, ()) = number.get::<Unknown>().ok_or_else(shape)?;
        let whole_track = unknown.type_atom.get::<OpaqueType>().is_some();
        if whole_track && source.stage != Stage::Track {
            return Err(CompileError::HandleStage {
                label: label.to_owned(),
            });
        }
        if unknown.type_atom != num_type(1) && !whole_track {
            return Err(shape());
        }
        let input = Input {
            label: label.into(),
            name: source.name.as_str().into(),
            component,
            width: source.width,
        };
        let stage = source.stage;
        inputs.insert(unknown.identity, Bound { input, stage });
    }
    Ok(())
}

/// The value of a run, when it is one number (a literal, an input, a computed node, a number
/// of a loop) or one value of a base type a constant computes.
fn one_number(parsed: &Parsed, ran: Ran) -> Result<Value, CompileError> {
    without_errors(parsed, ran.findings)?;
    let Some(term) = ran.value else {
        return Err(CompileError::NotOneNumber {
            found: "nothing".into(),
        });
    };
    let value = Value::new(term);
    match value.view() {
        View::Number(_)
        | View::Input(_)
        | View::Loop { .. }
        | View::Knob { .. }
        | View::Computed { .. } => Ok(value),
        _ => Err(CompileError::NotOneNumber {
            found: value.describe(),
        }),
    }
}

impl Residual {
    /// The frame stage with the givens' values, features and signals 0, knobs as written.
    pub fn frame(&self, givens: Givens) -> Values {
        self.frame_with(&Inputs::givens(givens))
    }

    /// The distance with the givens' values, features and signals 0, knobs as written.
    pub fn distance(&self, givens: Givens) -> f32 {
        self.distance_with(&Inputs::givens(givens))
    }

    /// The frame stage with all inputs and the values of base types its constants compute per
    /// frame, each given the functions it takes from `functions`.
    pub fn frame_made(&self, inputs: &Inputs, functions: &Functions) -> Frame {
        eval::frame(&self.program, inputs, &|index, values| {
            functions.value(index, values)
        })
    }

    /// The frame stage with all inputs: every node up to `Stage::Frame`.
    pub fn frame_with(&self, inputs: &Inputs) -> Values {
        eval::evaluate(&self.program, inputs, Stage::Frame)
    }

    /// The distance with all inputs, every stage on the CPU.
    pub fn distance_with(&self, inputs: &Inputs) -> f32 {
        eval::result(&self.program, inputs)[0]
    }

    /// Its signals tabulated over a track (`eval::tabulate`), without whole-track values.
    pub fn tabulate(&self, duration_seconds: f32, features: Features, knobs: &[f32]) -> Tables {
        eval::tabulate(self, duration_seconds, features, knobs)
    }

    /// Its whole-track values through `memo`, then its signals (`eval::tabulate_with`).
    pub fn tabulate_with(
        &self,
        duration_seconds: f32,
        features: Features,
        knobs: &[f32],
        inputs: TrackInputs,
        memo: &mut TrackMemo,
    ) -> Result<Tables, TrackError> {
        eval::tabulate_with(self, duration_seconds, features, knobs, inputs, memo)
    }
}

/// How many inputs wait for a value, as one line.
fn not_connected(holes: usize) -> String {
    match holes {
        1 => "1 input not connected".to_owned(),
        more => format!("{more} inputs not connected"),
    }
}
