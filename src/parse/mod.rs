//! The surface syntax: source text to a program of the core, its givens and the spans of its
//! places, and values back to text. logos lexes (`lex.rs`), chumsky parses into an AST
//! (`grammar.rs`, which holds the grammar), `givens.rs` makes a program with givens a function of
//! them, `resolve.rs` turns names into de Bruijn indices and the formers of the core, and `key.rs`
//! seals the keys of each scope. `print.rs` writes values so they read back where that is possible;
//! `supply.rs` runs a parsed program on values or types of its givens; `render.rs` renders errors
//! and findings with ariadne, the one place that makes text of them; `outline.rs` gives the spans
//! an editor rewrites, from the syntax tree alone. Knows the core; the core knows nothing of it.
//! Over 300 lines: the environment of the core, what parsing gives, its errors, and the four ways
//! to parse.

mod format;
mod givens;
mod grammar;
pub mod key;
mod layout;
mod lex;
mod names;
mod outline;
mod print;
pub mod record;
mod render;
mod resolve;
mod supply;

use std::collections::BTreeMap;

use chumsky::{
    error::{Rich, RichReason},
    input::{Input, Stream},
    prelude::*,
};

use nagelfluh_core::{
    data::{Data, Kind, Names},
    program::{Place, Program},
    run::{EvalError, Seen, run},
    value::Value,
};

use crate::{
    host::{Host, ModuleError},
    modules::{arithmetic, counting},
};

pub use format::{WIDTH, format_file, format_term};
pub use grammar::{BINARY, Level, NEGATION, Qualifier, Span};
pub(crate) use lex::{Token, with_comments};
pub use names::Scopes;
pub use outline::{
    Argument, ArgumentForm, Call, Outline, OutlineDefinition, OutlineFunction, OutlineParameter,
    OutlineProvide, OutlineUse, OutlineValue, names_in, outline, uses_of, written_as,
};
pub use print::{
    print, print_cut, print_cut_with, print_lines, print_type, print_type_lines, print_type_with,
    print_with, result_type,
};
pub use render::{
    Ran, Severity, message, message_with, render_errors, render_findings, render_findings_with,
    severity,
};
pub use supply::{
    Supply, SupplyError, check_seen_parsed_until, evaluate_parsed, evaluate_seen, evaluate_until,
};

/// The names a program may use without binding them, and their values.
pub type Environment = BTreeMap<String, Value>;

/// The environment of the core: the base types `Num`, `Int` and `Text` on level 1, `Any`,
/// `Atom` and `NatTree`, `nat`, and the functions of the operators. Built once per process, so
/// every program's `add` is one function.
pub fn core_environment() -> Environment {
    CORE.clone()
}

static CORE: std::sync::LazyLock<Environment> = std::sync::LazyLock::new(core);

fn core() -> Environment {
    let types = CORE_TYPES
        .iter()
        .filter_map(|name| Some(((*name).to_owned(), Value::known(core_type(name, None)?))));
    let nat = (counting::NAT.to_owned(), counting::nat());
    types.chain(arithmetic::operators()).chain([nat]).collect()
}

/// `Any`, made once: every use of it is the same data.
pub(crate) static ANY: std::sync::LazyLock<Data> =
    std::sync::LazyLock::new(|| Data::anything().expect("Any is a type"));

/// The names of the core that are types.
pub const CORE_TYPES: &[&str] = &["Num", "Int", "Text", "Any", "Atom", counting::NAT_TREE];

/// The names of the formers that are written as applications: `unbox a` and `fold f a`.
pub const UNBOX: &str = "unbox";
pub const FOLD: &str = "fold";

/// The name of the former `T*` is written with as an operator.
pub const REPETITION: &str = "many";

/// The core's type `name`: as it is without a level, or written `name@level`, which the base
/// types and `Atom` have [6.13], [10.3]. `None` for another name, and for `Any@n`.
pub fn core_type(name: &str, level: Option<Level>) -> Option<Data> {
    let base_type = |kinds: &[Kind]| Some(Data::kinds(kinds, level.unwrap_or(1)));
    match (name, level) {
        ("Num", _) => base_type(&[Kind::Whole, Kind::Fraction]),
        ("Int", _) => base_type(&[Kind::Whole]),
        ("Text", _) => base_type(&[Kind::Text]),
        ("Atom", None) => Data::atom().ok(),
        ("Atom", Some(level)) => Data::atom_on(level).ok(),
        ("Any", None) => Some(ANY.clone()),
        (counting::NAT_TREE, None) => Some(counting::nat_tree()),
        _ => None,
    }
}

/// A field of the record of a program's givens: its label, its type, and where it is first
/// written (`givens.rs`).
#[derive(Debug, Clone, PartialEq)]
pub struct Given {
    pub label: String,
    pub type_of: Value,
    pub span: Span,
}

/// A parsed program. Its free variables are what it reads from around it, the last read
/// outermost; place `p` is written at `places[p]`. With givens it is a function of the record
/// of them.
#[derive(Debug, Clone, PartialEq)]
pub struct Parsed {
    pub program: Program,
    pub givens: Vec<Given>,
    pub places: Vec<Span>,
    /// The names in scope at each place.
    pub scopes: Scopes,
    /// What the program reads from around it, in the order first read: the modules it uses
    /// and the values of its environment that are not plain data.
    pub read: Vec<Value>,
}

impl Parsed {
    /// What the program reads from around it, outermost first.
    pub fn around(&self) -> impl Iterator<Item = Value> + '_ {
        self.read.iter().rev().cloned()
    }

    /// The names in scope at `place`, with what `seen`, the places of a check of this program,
    /// says they are.
    pub fn names_at(&self, place: Option<Place>, seen: &Seen) -> Names {
        self.scopes.names_at(place, seen)
    }

    /// The names in scope where the program gives its result: after its definitions.
    pub fn result_names(&self, seen: &Seen) -> Names {
        let mut program = self.body();
        let mut last = None;
        while let Program::Define { value, body, .. } = program {
            if let Program::At(place, _) = value.as_ref() {
                last = Some(place.0);
            }
            program = body;
        }
        last.map_or_else(Names::default, |place| self.scopes.names_after(place, seen))
    }

    /// What is run: the program, or with givens the body of the function it is, whose
    /// parameter, the record of the givens, is the innermost input.
    pub fn body(&self) -> &Program {
        let mut program = &self.program;
        if self.givens.is_empty() {
            return program;
        }
        loop {
            match program {
                Program::At(_, inside) => program = inside,
                Program::Lambda { body, .. } => return body,
                other => return other,
            }
        }
    }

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
    #[error("{name} is not defined{}", .provided_by.as_ref().map_or(String::new(), |m| format!("; the module {m} provides it")))]
    Unbound {
        name: String,
        span: Span,
        /// A module the host knows that provides the name.
        provided_by: Option<String>,
    },
    #[error("no module {name}, known: {}", .known.join(", "))]
    UnknownModule {
        name: String,
        span: Span,
        known: Vec<String>,
    },
    #[error("module {name}: {error}")]
    Module {
        name: String,
        span: Span,
        error: Box<ModuleError>,
    },
    #[error("given {label} has another type than where it is first given")]
    GivenConflict {
        label: String,
        span: Span,
        first: Span,
    },
    #[error("{name} is defined twice")]
    DefinedTwice {
        name: String,
        span: Span,
        first: Span,
    },
    #[error("{name} has no levels; Num, Int, Text and Atom do")]
    NoLevels { name: String, span: Span },
    #[error("{name} is a former: {takes}")]
    FormerAlone {
        name: String,
        takes: &'static str,
        span: Span,
    },
    #[error("type of the given: {error}")]
    GivenType { span: Span, error: EvalError },
    #[error("no provide")]
    NoProvide { span: Span },
    #[error("given in the type of a given")]
    GivenInGivenType { span: Span },
    #[error("given without a label")]
    UnlabelledGiven { span: Span },
    /// A name that is not defined, and why, as the host's owner says (`Host::set_absent`).
    #[error("{why}")]
    Absent {
        name: String,
        why: String,
        span: Span,
    },
}

impl SyntaxError {
    pub fn span(&self) -> Span {
        match self {
            SyntaxError::Unexpected { span, .. }
            | SyntaxError::Invalid { span, .. }
            | SyntaxError::Unbound { span, .. }
            | SyntaxError::UnknownModule { span, .. }
            | SyntaxError::Module { span, .. }
            | SyntaxError::GivenConflict { span, .. }
            | SyntaxError::DefinedTwice { span, .. }
            | SyntaxError::NoLevels { span, .. }
            | SyntaxError::FormerAlone { span, .. }
            | SyntaxError::GivenType { span, .. }
            | SyntaxError::NoProvide { span }
            | SyntaxError::GivenInGivenType { span }
            | SyntaxError::UnlabelledGiven { span }
            | SyntaxError::Absent { span, .. } => span.clone(),
        }
    }
}

/// A term, which may start with definitions.
pub fn parse_term(source: &str, environment: &Environment) -> Result<Parsed, Vec<SyntaxError>> {
    let ast = grammar::term_grammar()
        .parse(input(source))
        .into_result()
        .map_err(syntax_errors)?;
    resolved(Vec::new(), ast, environment, None)
}

/// A file: `use` lines, definitions, each name once among both, then `provide` and the term it
/// provides. `host` gives the modules it uses.
pub fn parse_file(
    source: &str,
    environment: &Environment,
    host: &Host,
) -> Result<Parsed, Vec<SyntaxError>> {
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
    match resolved(file.statements, provided.term, environment, Some(host)) {
        Ok(parsed) if errors.is_empty() => Ok(parsed),
        Ok(_) => Err(errors),
        Err(more) => Err(errors.into_iter().chain(more).collect()),
    }
}

/// `parse_file` going on past its errors, for an editor: the program as far as the grammar's
/// recovery keeps it, a name not bound, a value that did not parse and a missing `provide`
/// each `!`, and every error. `None` when the grammar keeps nothing of the file.
pub fn parse_file_recovering(
    source: &str,
    environment: &Environment,
    host: &Host,
) -> (Option<Parsed>, Vec<SyntaxError>) {
    let (file, errors) = grammar::file_grammar()
        .parse(input(source))
        .into_output_errors();
    let mut errors = syntax_errors(errors);
    let Some(file) = file else {
        return (None, errors);
    };
    errors.extend(defined_twice(&file.statements));
    let provided = match file.provided {
        Some(provided) => provided.term,
        None => {
            errors.push(SyntaxError::NoProvide {
                span: source.len()..source.len(),
            });
            grammar::Ast::Sum(Vec::new())
        }
    };
    let (parsed, more) = parsed(file.statements, provided, environment, Some(host));
    errors.extend(more);
    (Some(parsed), errors)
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
            value: resolved(Vec::new(), statement.value, environment, None)?,
        }),
        grammar::Line::Term(ast) => Ok(Line::Term(resolved(Vec::new(), ast, environment, None)?)),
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

fn resolved(
    statements: Vec<grammar::Statement>,
    provided: grammar::Ast,
    environment: &Environment,
    host: Option<&Host>,
) -> Result<Parsed, Vec<SyntaxError>> {
    let (parsed, errors) = parsed(statements, provided, environment, host);
    match errors.is_empty() {
        true => Ok(parsed),
        false => Err(errors),
    }
}

/// `statements`, then the term `provided`, as one program: a function of the record of its
/// givens when it has any (`givens.rs`), resolved as any function is. With every error.
fn parsed(
    statements: Vec<grammar::Statement>,
    provided: grammar::Ast,
    environment: &Environment,
    host: Option<&Host>,
) -> (Parsed, Vec<SyntaxError>) {
    let (ast, fields, mut errors) = givens::as_function(statements, provided);
    let resolved = resolve::resolve(&ast, environment, host);
    errors.extend(resolved.errors);
    let mut parsed = Parsed {
        program: resolved.program,
        givens: Vec::new(),
        places: resolved.places,
        scopes: resolved.scopes,
        read: resolved.read,
    };
    parsed.givens = given_types(&parsed, &fields);
    (parsed, errors)
}

/// The fields of the givens with their types, read off the domain of the function `parsed` is;
/// `!` for a type that has errors.
fn given_types(parsed: &Parsed, fields: &[givens::Field]) -> Vec<Given> {
    if fields.is_empty() {
        return Vec::new();
    }
    let around: Vec<Value> = parsed.around().collect();
    let domain = match run(&parsed.program.without_places(), &around).map(|ran| ran.value) {
        Ok(Value::Closure(function)) => function.domain.shifted(1),
        _ => Value::nothing(),
    };
    let types = record::fields(&domain).unwrap_or_default();
    let type_of = |label: &str| {
        let found = types.iter().find(|(field, _)| field == label);
        found.map_or_else(Value::nothing, |(_, type_of)| type_of.clone())
    };
    fields
        .iter()
        .map(|field| Given {
            label: field.label.to_owned(),
            type_of: type_of(field.label),
            span: field.span.clone(),
        })
        .collect()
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
