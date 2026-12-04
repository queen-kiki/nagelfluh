//! A scene from source text: parse, check, run on unknowns of its givens, and lower its value,
//! one number, to a residual program. Where the numbers of each input come from, and at which
//! stage they are known, is the caller's description (`Source`), not the language's. The one
//! entry point for a caller.

use std::collections::HashMap;

use nagelfluh_module::{GivenStage, Kind, Module, Type, Width};

use crate::{
    eval::{self, Features, Givens, Inputs, Tables, Values},
    kernel::{
        Boxed, Finding, FindingKind, Identities, Named, Ran, Severity, Term, Unknown, alternatives,
        num_type,
    },
    parse::{
        Parsed, Span, Supply, SupplyError, SyntaxError, environment_with_features, evaluate_parsed,
        parse_file, render_errors, render_findings, unknowns_of_givens,
    },
    residual::{Bound, Input, LowerError, Parameter, Residual, Stage, lower},
    value::{Value, View},
};

/// Where the numbers of an input label come from: the caller's name of them, how many there
/// are, and the stage they are known at.
#[derive(Clone, Debug, PartialEq)]
pub struct Source {
    pub label: String,
    /// A parameter of the WGSL function for a pixel source; the key of the host's values else.
    pub name: String,
    pub width: usize,
    pub stage: Stage,
}

/// The sources of a module's givens of numbers: per pixel, per frame or per track as declared.
pub fn sources_of(module: &Module) -> Vec<Source> {
    let mut sources = Vec::new();
    for declaration in &module.declarations {
        let Kind::Given(given) = &declaration.kind else {
            continue;
        };
        let Type::Num(Width::Literal(width)) = given.ty else {
            continue;
        };
        let (name, stage) = match &given.stage {
            GivenStage::Pixel { wgsl } => (wgsl.clone(), Stage::Pixel),
            GivenStage::Frame => (declaration.name.clone(), Stage::Frame),
            GivenStage::Track => (declaration.name.clone(), Stage::Track),
        };
        sources.push(Source {
            label: declaration.name.clone(),
            name,
            width: width as usize,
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
    #[error("{} holes", .holes.len())]
    Open {
        holes: Vec<OpenHole>,
        parsed: Box<Parsed>,
        findings: Vec<Finding>,
    },
    #[error("input {found} is not a label over numbers")]
    InputShape { found: String },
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

/// Parses `source` with the features of a track named `features` in its environment, checks
/// it (a program with holes stops here, `CompileError::Open`), runs it on unknowns of its givens bound to `sources`, and lowers its value, which must be
/// one number.
pub fn compile(
    source: &str,
    sources: &[Source],
    features: &[String],
) -> Result<Compiled, CompileError> {
    let environment = environment_with_features(features);
    let parsed = parse_file(source, &environment).map_err(CompileError::Syntax)?;
    let checked = evaluate_parsed(&parsed, Supply::Types)?;
    if !parsed.holes.is_empty() {
        return Err(open(parsed, checked.findings));
    }
    let findings = without_errors(&parsed, checked.findings)?;
    let givens = unknowns_of_givens(&parsed, &mut Identities::new())?;
    let inputs = bind(&givens, sources)?;
    let ran = evaluate_parsed(&parsed, Supply::Values(&givens))?;
    let value = one_number(&parsed, ran)?;
    let lowered = lower(&value, &inputs)?;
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
    };
    Ok(Compiled {
        residual,
        parsed,
        findings,
    })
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

/// Each unknown of the givens, bound to its label's source. A given is a tuple of labels, each
/// over unknown numbers.
fn bind(givens: &[Term], sources: &[Source]) -> Result<HashMap<u64, Bound>, CompileError> {
    let mut inputs = HashMap::new();
    for given in givens {
        for word in alternatives(given) {
            for atom in word {
                bind_label(&atom, sources, &mut inputs)?;
            }
        }
    }
    Ok(inputs)
}

fn bind_label(
    atom: &Term,
    sources: &[Source],
    inputs: &mut HashMap<u64, Bound>,
) -> Result<(), CompileError> {
    let shape = || CompileError::InputShape {
        found: atom.to_string(),
    };
    let (Boxed, content) = atom.get::<Boxed>().ok_or_else(shape)?;
    let (label, numbers) = content.split_first().ok_or_else(shape)?;
    let (Named { name: label, .. }, ()) = label.get::<Named>().ok_or_else(shape)?;
    let source = sources
        .iter()
        .find(|s| *s.label == **label)
        .ok_or_else(|| CompileError::NoSource {
            label: label.to_string(),
        })?;
    if source.width != numbers.len() {
        return Err(CompileError::InputWidth {
            label: label.to_string(),
            found: numbers.len(),
            source_width: source.width,
        });
    }
    if source.stage == Stage::Constant {
        return Err(CompileError::ConstantSource {
            label: label.to_string(),
        });
    }
    for (component, number) in numbers.iter().enumerate() {
        let (unknown, ()) = number.get::<Unknown>().ok_or_else(shape)?;
        if unknown.type_atom != num_type(1) {
            return Err(shape());
        }
        let input = Input {
            label: label.clone(),
            name: source.name.as_str().into(),
            component,
            width: source.width,
        };
        let stage = source.stage;
        inputs.insert(unknown.identity, Bound { input, stage });
    }
    Ok(())
}

/// The value of a run, when it is one number: a literal, an input, a computed node or a number
/// of a loop.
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
        | View::Computed { .. }
        | View::Loop { .. }
        | View::Knob { .. }
        | View::Filtered { .. } => Ok(value),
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

    /// The frame stage with all inputs: every node up to `Stage::Frame`.
    pub fn frame_with(&self, inputs: &Inputs) -> Values {
        eval::evaluate(&self.program, inputs, Stage::Frame)
    }

    /// The distance with all inputs, every stage on the CPU.
    pub fn distance_with(&self, inputs: &Inputs) -> f32 {
        eval::result(&self.program, inputs)[0]
    }

    /// Its signals tabulated over a track (`eval::tabulate`).
    pub fn tabulate(&self, duration_seconds: f32, features: Features, knobs: &[f32]) -> Tables {
        eval::tabulate(self, duration_seconds, features, knobs)
    }
}
