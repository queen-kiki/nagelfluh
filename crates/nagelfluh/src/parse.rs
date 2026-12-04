//! The surface syntax: source text to a kernel `Program`, its givens and the spans of its
//! places, and values back to text. logos lexes (`lex.rs`), chumsky parses into an AST
//! (`grammar.rs`, which holds the grammar), `resolve.rs` turns names into de Bruijn indices
//! and the environment's values. `print.rs` writes values so they read back where that is
//! possible; `supply.rs` runs a parsed program on values, types or unknowns of its givens;
//! `render.rs` renders errors and findings with ariadne, the one place that makes text of them.
//! Knows the kernel; the kernel knows nothing of it.

mod grammar;
mod lex;
mod print;
mod render;
mod resolve;
mod supply;

use std::collections::BTreeMap;

use chumsky::{
    error::{Rich, RichReason},
    input::{Input, Stream},
    prelude::*,
};

use crate::{
    builtin::bridge,
    kernel::{Place, Program, Term, iterate, num_type, text_type},
    modules::{arithmetic, features, filters},
};

pub use grammar::Span;
pub use print::print;
pub use render::{message, render_errors, render_findings};
pub use supply::{Supply, SupplyError, evaluate_parsed, unknowns_of_givens};

/// The names a program may use without binding them, and their values.
pub type Environment = BTreeMap<String, Term>;

/// The environment of the core: the base types `Num` and `Text` on level 1, the builtins of the
/// arithmetic module, `iterate` and the filters.
pub fn core_environment() -> Environment {
    let mut environment = Environment::from([
        ("Num".to_owned(), num_type(1)),
        ("Text".to_owned(), text_type(1)),
    ]);
    environment.extend(bridge(&arithmetic::module()).builtins);
    environment.insert("iterate".to_owned(), iterate());
    environment.extend(filters::filters());
    environment
}

/// The core environment with the features of a track named `names`.
pub fn environment_with_features(names: &[String]) -> Environment {
    let mut environment = core_environment();
    environment.extend(features::features(names));
    environment
}

/// An input of a program: the program computing its type, closed, and where it is written.
#[derive(Debug, Clone, PartialEq)]
pub struct Given {
    pub type_of: Program,
    pub span: Span,
}

/// A parsed program: free variable `i` from the outside is given `i`; place `p` is written at
/// `places[p]`; `holes` are the places of its holes.
#[derive(Debug, Clone, PartialEq)]
pub struct Parsed {
    pub program: Program,
    pub givens: Vec<Given>,
    pub places: Vec<Span>,
    pub holes: Vec<Place>,
}

impl Parsed {
    /// Where `place` is written.
    pub fn span(&self, place: Place) -> Option<Span> {
        self.places.get(place.0 as usize).cloned()
    }
}

/// What a line at a prompt is.
#[derive(Debug, Clone, PartialEq)]
pub enum Line {
    /// `name = value;`, to stay for later lines.
    Definition {
        name: String,
        value: Parsed,
    },
    Term(Parsed),
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum SyntaxError {
    #[error("found {found}, expected {expected}")]
    Unexpected {
        span: Span,
        found: String,
        expected: String,
    },
    #[error("{message}")]
    Invalid { span: Span, message: String },
    #[error("{name} is not defined")]
    Unbound { name: String, span: Span },
    #[error("{name} is defined twice")]
    DefinedTwice {
        name: String,
        span: Span,
        first: Span,
    },
    #[error("no provide")]
    NoProvide { span: Span },
    #[error("given in the type of a given")]
    GivenInGivenType { span: Span },
    #[error("type of a given uses parameter {name}")]
    GivenTypeUsesParameter { name: String, span: Span },
}

impl SyntaxError {
    pub fn span(&self) -> Span {
        match self {
            SyntaxError::Unexpected { span, .. }
            | SyntaxError::Invalid { span, .. }
            | SyntaxError::Unbound { span, .. }
            | SyntaxError::DefinedTwice { span, .. }
            | SyntaxError::NoProvide { span }
            | SyntaxError::GivenInGivenType { span }
            | SyntaxError::GivenTypeUsesParameter { span, .. } => span.clone(),
        }
    }
}

/// A term, which may start with definitions.
pub fn parse_term(source: &str, environment: &Environment) -> Result<Parsed, Vec<SyntaxError>> {
    let ast = grammar::term_grammar()
        .parse(input(source))
        .into_result()
        .map_err(syntax_errors)?;
    resolved(&ast, environment)
}

/// A file: definitions, each name once, then `provide` and the term it provides.
pub fn parse_file(source: &str, environment: &Environment) -> Result<Parsed, Vec<SyntaxError>> {
    let file = grammar::file_grammar()
        .parse(input(source))
        .into_result()
        .map_err(syntax_errors)?;
    let mut errors = defined_twice(&file.statements);
    let Some(provided) = file.provided else {
        errors.push(SyntaxError::NoProvide {
            span: source.len()..source.len(),
        });
        return Err(errors);
    };
    let ast = grammar::definitions(file.statements, provided);
    match resolved(&ast, environment) {
        Ok(parsed) if errors.is_empty() => Ok(parsed),
        Ok(_) => Err(errors),
        Err(more) => Err(errors.into_iter().chain(more).collect()),
    }
}

/// A line at a prompt: one definition, or a term.
pub fn parse_line(source: &str, environment: &Environment) -> Result<Line, Vec<SyntaxError>> {
    let line = grammar::line_grammar()
        .parse(input(source))
        .into_result()
        .map_err(syntax_errors)?;
    match line {
        grammar::Line::Definition(statement) => Ok(Line::Definition {
            name: statement.name.to_owned(),
            value: resolved(&statement.value, environment)?,
        }),
        grammar::Line::Term(ast) => Ok(Line::Term(resolved(&ast, environment)?)),
    }
}

/// A second top-level definition of a name is an error at the second.
fn defined_twice(statements: &[grammar::Statement]) -> Vec<SyntaxError> {
    let mut first: BTreeMap<&str, &Span> = BTreeMap::new();
    let mut errors = Vec::new();
    for statement in statements {
        match first.get(statement.name) {
            Some(span) => errors.push(SyntaxError::DefinedTwice {
                name: statement.name.to_owned(),
                span: statement.span.clone(),
                first: (*span).clone(),
            }),
            None => {
                first.insert(statement.name, &statement.span);
            }
        }
    }
    errors
}

fn resolved(ast: &grammar::Ast, environment: &Environment) -> Result<Parsed, Vec<SyntaxError>> {
    let resolved = resolve::resolve(ast, environment);
    if !resolved.errors.is_empty() {
        return Err(resolved.errors);
    }
    Ok(Parsed {
        program: resolved.program,
        givens: resolved.givens,
        places: resolved.places,
        holes: resolved.holes,
    })
}

/// The tokens of `source` as the parser's input.
fn input(source: &str) -> Tokens<'_> {
    let tokens: Vec<(lex::Token, SimpleSpan)> = lex::tokens(source)
        .map(|(token, span)| (token, SimpleSpan::from(span)))
        .collect();
    let end = SimpleSpan::from(source.len()..source.len());
    Stream::from_iter(tokens).map(end, |x| x)
}

type Tokens<'s> = chumsky::input::MappedInput<
    's,
    lex::Token<'s>,
    SimpleSpan,
    Stream<std::vec::IntoIter<(lex::Token<'s>, SimpleSpan)>>,
>;

fn syntax_errors(errors: Vec<Rich<lex::Token, SimpleSpan>>) -> Vec<SyntaxError> {
    errors.iter().map(syntax_error).collect()
}

fn syntax_error(error: &Rich<lex::Token, SimpleSpan>) -> SyntaxError {
    let span = error.span().into_range();
    match error.reason() {
        RichReason::Custom(message) => SyntaxError::Invalid {
            span,
            message: message.clone(),
        },
        RichReason::ExpectedFound { expected, found } => SyntaxError::Unexpected {
            span,
            found: found
                .as_ref()
                .map_or("the end".to_owned(), |t| format!("'{}'", **t)),
            expected: expected
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", "),
        },
    }
}
