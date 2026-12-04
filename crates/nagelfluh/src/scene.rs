//! A scene from source text: parse in an environment of the track's features, check that it is a
//! distance (`Num 1`), evaluate, lower to a residual program, and run its frame stage. The one entry point for a caller.

use std::ops::Range;

use crate::{
    environment::Environment,
    eval::{self, Features, Givens, Inputs, Tables, TabulateError, TrackGivens, TrackMemo, Values},
    kernel::{Checker, Term, TypeError, num_type},
    modules::scene,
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
    /// The program checks but has holes: inputs not connected yet, where each is.
    #[error("{} not connected", if .0.len() == 1 { "1 input".to_owned() } else { format!("{} inputs", .0.len()) })]
    Open(Vec<Option<Range<usize>>>),
}

impl CompileError {
    /// Where in the source each error belongs, with its message.
    pub fn located(&self) -> Vec<(Option<Range<usize>>, String)> {
        match self {
            CompileError::Syntax(errors) => errors
                .iter()
                .map(|e| (Some(e.span.clone()), e.message.clone()))
                .collect(),
            CompileError::Open(holes) => holes
                .iter()
                .map(|span| (span.clone(), "not connected".to_owned()))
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
    lower_in(&term, &environment)
}

/// Checks a parsed scene against `Num 1`, evaluates it and lowers its value, in one evaluation
/// session, with the standard modules.
pub fn lower(term: &Term) -> Result<Residual, CompileError> {
    lower_in(term, &Environment::new(&[]))
}

/// The editor's graph of a source in `environment`.
pub fn editor_graph(
    source: &str,
    environment: &Environment,
) -> Result<crate::editor::EditorGraph, CompileError> {
    let term = parse_in(source, environment)
        .map_err(CompileError::Syntax)?
        .ok_or(CompileError::Empty)?;
    session(|| {
        let mut checker = checker_in(environment);
        let roles = |name: &str| environment.type_role(name);
        Ok(crate::editor::graph(&term, &mut checker, &roles)?)
    })
}

/// A closed term of any type checked, evaluated and lowered: an editor node's probe.
pub fn lower_probe(term: &Term, environment: &Environment) -> Result<Residual, CompileError> {
    session(|| {
        checker_in(environment).infer(term)?;
        Ok(crate::residual::lower_value(&Value::evaluate(term))?)
    })
}

/// A checker whose `add` (if the environment has one) adds variable widths.
fn checker_in(environment: &Environment) -> Checker {
    match environment.lookup("add", 0..0) {
        Some(add) => Checker::with_nat_add(add),
        None => Checker::new(),
    }
}

/// As `lower`, with the names of `environment`; its `add` adds variable widths.
pub fn lower_in(term: &Term, environment: &Environment) -> Result<Residual, CompileError> {
    session(|| {
        let mut checker = match environment.lookup("add", 0..0) {
            Some(add) => Checker::with_nat_add(add),
            None => Checker::new(),
        };
        // Holes first: the editor's walk checks a program with holes, the result one included,
        // which inferring the whole program cannot.
        let mut walk = checker_in(environment);
        let roles = |name: &str| environment.type_role(name);
        if crate::editor::graph(term, &mut walk, &roles).is_ok() && !walk.holes().is_empty() {
            let holes = walk.holes().iter().map(|(span, _)| span.clone()).collect();
            return Err(CompileError::Open(holes));
        }
        result_type(term, &mut checker)?;
        Ok(lower_scene(&Value::evaluate(term))?)
    })
}

/// Checks a scene's result is a distance, `Num 1`.
fn result_type(term: &Term, checker: &mut Checker) -> Result<(), TypeError> {
    let ty = checker.infer(term)?;
    checker.convert(&ty, &num_type(1)).map_err(|_| TypeError {
        message: format!("a distance is a Num 1, found {}", checker.show(&ty)),
        span: term.span(),
    })
}

impl Residual {
    /// Tabulates the signals over the track, once per edit.
    pub fn tabulate(&self, track: &Track, features: Features) -> Result<Tables, TabulateError> {
        self.tabulate_with(track, features, &|_| None, &mut TrackMemo::default())
    }

    /// Tabulates the signals and computes the whole-track values, the track givens supplied by
    /// the host, through `memo`, which the host keeps across edits.
    pub fn tabulate_with(
        &self,
        track: &Track,
        features: Features,
        givens: TrackGivens,
        memo: &mut TrackMemo,
    ) -> Result<Tables, TabulateError> {
        eval::tabulate(self, track.duration_seconds, features, givens, memo)
    }

    /// The frame stage with the givens' values: every node up to `Stage::Frame`.
    pub fn frame_with(&self, givens: Givens, features: Features, tables: &Tables) -> Values {
        self.frame_with_knobs(givens, features, tables, &[])
    }

    /// As `frame_with`, the knobs at `knobs` (by index into `Residual::knobs`) instead of their
    /// boxed values.
    pub fn frame_with_knobs(
        &self,
        givens: Givens,
        features: Features,
        tables: &Tables,
        knobs: &[f32],
    ) -> Values {
        let inputs = Inputs {
            givens,
            time: 0.0,
            features,
            tables,
            knobs,
        };
        eval::evaluate(&self.program, &inputs, Stage::Frame)
    }

    /// The frame stage at time `time`, the givens being the module `scene`'s.
    pub fn frame(&self, time: f32, features: Features, tables: &Tables) -> Values {
        self.frame_with(&scene::givens([0.0; 3], time), features, tables)
    }

    /// The distance at `position` and `time`, every stage on the CPU.
    pub fn distance(
        &self,
        position: [f32; 3],
        time: f32,
        features: Features,
        tables: &Tables,
    ) -> f32 {
        let givens = scene::givens(position, time);
        let inputs = Inputs {
            givens: &givens,
            time,
            features,
            tables,
            knobs: &[],
        };
        eval::result(&self.program, &inputs)[0]
    }
}
