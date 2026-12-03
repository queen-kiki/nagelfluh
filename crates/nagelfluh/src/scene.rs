//! A scene from source text: parse in an environment of the track's features, check that it is a
//! distance (`Num 1`), evaluate, lower to a residual program, and run its frame stage. The one entry point for a caller.

use std::ops::Range;

use crate::{
    environment::Environment,
    eval::{self, Features, Inputs, Tables, Values},
    kernel::{Checker, Term, TypeError, num_type},
    parse::{SyntaxError, parse_in, render},
    residual::{LowerError, Residual, Stage, lower_scene},
    value::{Value, session},
};

/// What a scene may read of the track: the names of its features, each a scalar function of
/// time in seconds, and its length.
#[derive(Clone, Debug)]
pub struct Track {
    pub features: Vec<String>,
    pub duration_seconds: f32,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum CompileError {
    #[error("{}", .0.first().map_or("syntax error", |e| e.message.as_str()))]
    Syntax(Vec<SyntaxError>),
    #[error("empty scene")]
    Empty,
    #[error(transparent)]
    Type(#[from] TypeError),
    #[error(transparent)]
    Lower(#[from] LowerError),
}

impl CompileError {
    /// Where in the source each error belongs, with its message.
    pub fn located(&self) -> Vec<(Option<Range<usize>>, String)> {
        match self {
            CompileError::Syntax(errors) => errors
                .iter()
                .map(|e| (Some(e.span.clone()), e.message.clone()))
                .collect(),
            other => vec![(other.span(), other.to_string())],
        }
    }

    fn span(&self) -> Option<Range<usize>> {
        match self {
            CompileError::Lower(error) => error.span(),
            CompileError::Type(error) => error.span.clone(),
            _ => None,
        }
    }

    /// The errors drawn under the source, for a terminal.
    pub fn render(&self, src: &str) -> String {
        render(
            src,
            self.located()
                .into_iter()
                .map(|(span, message)| (span.unwrap_or(0..0), message)),
        )
    }
}

/// Parses and lowers a scene: a term whose value is a distance.
pub fn compile(source: &str, track: &Track) -> Result<Residual, CompileError> {
    let environment = Environment::new(&track.features);
    let term = parse_in(source, &environment)
        .map_err(CompileError::Syntax)?
        .ok_or(CompileError::Empty)?;
    lower(&term)
}

/// Checks a parsed scene against `Num 1`, evaluates it and lowers its value, in one evaluation
/// session.
pub fn lower(term: &Term) -> Result<Residual, CompileError> {
    session(|| {
        let mut checker = Checker::new();
        let ty = checker.infer(term)?;
        checker.convert(&ty, &num_type(1)).map_err(|_| TypeError {
            message: format!("a distance is a Num 1, found {}", checker.show(&ty)),
            span: term.span(),
        })?;
        Ok(lower_scene(&Value::evaluate(term))?)
    })
}

impl Residual {
    /// Tabulates the signals over the track, once per edit.
    pub fn tabulate(&self, track: &Track, features: Features) -> Tables {
        eval::tabulate(self, track.duration_seconds, features)
    }

    /// The frame stage at time `time`: every node up to `Stage::Frame`.
    pub fn frame(&self, time: f32, features: Features, tables: &Tables) -> Values {
        let inputs = Inputs {
            position: [0.0; 3],
            time,
            features,
            tables,
        };
        eval::evaluate(&self.program, &inputs, Stage::Frame)
    }

    /// The distance at `position` and `time`, every stage on the CPU.
    pub fn distance(
        &self,
        position: [f32; 3],
        time: f32,
        features: Features,
        tables: &Tables,
    ) -> f32 {
        let inputs = Inputs {
            position,
            time,
            features,
            tables,
        };
        eval::result(&self.program, &inputs)[0]
    }
}
