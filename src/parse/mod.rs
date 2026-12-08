//! The surface syntax: source text to a program of the core, its givens and the spans of its
//! places, and values back to text. logos lexes (`lex.rs`), chumsky parses into an AST
//! (`grammar.rs`, which holds the grammar), `open.rs` finds the bracket left open where a closing
//! one is expected, `root.rs` makes a file the record of its items and a function of each given,
//! `resolve.rs` turns names into de Bruijn indices and the formers of the core, and `key.rs`
//! seals the keys of each scope. `print.rs` writes values so they read back where that is possible;
//! `supply.rs` runs a parsed program on values or types of its givens; `render.rs` renders errors
//! and findings with ariadne, the one place that makes text of them; `outline.rs` gives the spans
//! an editor rewrites, from the syntax tree alone. Knows the core; the core knows nothing of it.
//! Over 300 lines: the environment of the core, what parsing gives, its errors, and the four ways
//! to parse.

mod format;
mod grammar;
pub mod key;
mod layout;
mod lex;
mod open;
mod outline;
mod print;
pub mod record;
mod render;
mod resolve;
mod root;
mod scope;
mod supply;
mod warnings;

use std::collections::BTreeMap;

use chumsky::{
    error::{Rich, RichPattern, RichReason},
    input::{Input, Stream},
    prelude::*,
};

use nagelfluh_core::{
    data::{Data, Names},
    program::{Place, Program},
    run::{Seen, run},
    value::Value,
};

use crate::{
    host::{Host, ModuleError},
    modules::counting,
};

pub use format::{WIDTH, format_file, format_term};
pub use grammar::{Level, Qualifier, Span, StatementKind};
pub(crate) use lex::{KEYWORDS, Token, with_comments};
pub use open::Open;
pub use outline::{
    Argument, ArgumentForm, Call, Outline, OutlineDefinition, OutlineFunction, OutlineParameter,
    OutlineUse, OutlineValue, names_in, outline, uses_of, written_as,
};
pub use print::{
    print, print_cut, print_cut_with, print_lines, print_type, print_type_lines, print_type_with,
    print_with, result_type,
};
pub use render::{
    Ran, Severity, message, message_with, related, render_errors, render_findings,
    render_findings_with, render_warnings, severity,
};
pub use scope::Scopes;
pub use supply::{
    Supply, SupplyError, check_seen_parsed_until, evaluate_parsed, evaluate_seen, evaluate_until,
};
pub use warnings::{Warning, WarningKind, warnings};

/// The names a program may use without binding them, and their values.
pub type Environment = BTreeMap<String, Value>;

/// The environment of the core: `NatTree`, the type of chains of boxes that count. Built once per
/// process. The core's types are keywords.
pub fn core_environment() -> Environment {
    CORE.clone()
}

static CORE: std::sync::LazyLock<Environment> = std::sync::LazyLock::new(core);

fn core() -> Environment {
    let nat_tree = (
        counting::NAT_TREE.to_owned(),
        Value::known(counting::nat_tree()),
    );
    [nat_tree].into_iter().collect()
}

/// `Any`, made once: every use of it is the same data.
pub(crate) static ANY: std::sync::LazyLock<Data> =
    std::sync::LazyLock::new(|| Data::anything().expect("Any is a type"));

/// The core's types, which are keywords.
pub const BASE_TYPES: &[&str] = &["Atom", "Univ"];

/// The core's type `name`: as it is without a level, or written `name@level` [10.3], [10.6].
/// `Atom` without a level is every atom; `Univ` has one, `Univ@n` being the type of the values
/// on level `n`, `Atom@(n+1)*` [10.9]. `None` for one written otherwise. `Any`, `Atom*`, is the
/// prelude's.
pub fn core_type(name: &str, level: Option<Level>) -> Option<Data> {
    match (name, level) {
        ("Atom", None) => Data::atom().ok(),
        ("Atom", Some(level)) => Data::atom_on(level).ok(),
        ("Univ", Some(level)) => Data::atom_on(level + 1).ok()?.many().ok(),
        _ => None,
    }
}

/// A given of a file: its name, its type, and where the name is written (`root.rs`).
#[derive(Debug, Clone, PartialEq)]
pub struct Given {
    pub label: String,
    pub type_of: Value,
    pub span: Span,
}

/// A parsed program. Its free variables are what it reads from around it, the last read
/// outermost; place `p` is written at `places[p]`. Of a file, the program is its root, which
/// with givens ends in the function of the first (`root.rs`).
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
    /// What resolving found that does nothing or may not be meant; the joins of definitions
    /// are judged after a check (`warnings`).
    pub warnings: Vec<Warning>,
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
        let mut program = &self.program;
        let mut last = None;
        while let Program::Define { value, body, .. } = program {
            if let Program::At(place, _) = value.as_ref() {
                last = Some(place.0);
            }
            program = body;
        }
        last.map_or_else(Names::default, |place| self.scopes.names_after(place, seen))
    }

    /// Where `place` is written.
    pub fn span(&self, place: Place) -> Option<Span> {
        self.places.get(place.0 as usize).cloned()
    }
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum SyntaxError {
    #[error("found {found}, expected {expected}")]
    Unexpected {
        span: Span,
        found: String,
        expected: String,
        /// Where a closing bracket is expected, the bracket left open (`open.rs`).
        open: Option<Open>,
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
    #[error("the labels of this are not known where it is used")]
    UnknownLabels { span: Span },
    #[error("no attribute {name}")]
    UnknownAttribute { name: String, span: Span },
    #[error("{name} has no levels; Atom and Univ do")]
    NoLevels { name: String, span: Span },
    #[error("{}", if .name == "Univ" { "Univ has a level: Univ@n".to_owned() } else { format!("{} has no levels", .name) })]
    Level { name: String, span: Span },
    /// A `native def` whose name the native module of its file does not have.
    #[error("no native {name}")]
    NotNative { name: String, span: Span },
    /// A `native def` of a function whose type has another number of arrows.
    #[error("native {name} takes {arity} argument(s)")]
    NativeArity {
        name: String,
        arity: usize,
        span: Span,
    },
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
            | SyntaxError::UnknownLabels { span }
            | SyntaxError::UnknownAttribute { span, .. }
            | SyntaxError::NoLevels { span, .. }
            | SyntaxError::Level { span, .. }
            | SyntaxError::NotNative { span, .. }
            | SyntaxError::NativeArity { span, .. }
            | SyntaxError::Absent { span, .. } => span.clone(),
        }
    }
}

/// A term, which may start with definitions.
pub fn parse_term(source: &str, environment: &Environment) -> Result<Parsed, Vec<SyntaxError>> {
    let ast = grammar::term_grammar()
        .parse(input(source))
        .into_result()
        .map_err(|errors| syntax_errors(source, errors))?;
    resolved(Vec::new(), ast, environment, None)
}

/// A term of the native module `module`, whose `key` is the module's (`key::native`).
pub fn parse_native_term(
    source: &str,
    environment: &Environment,
    module: &str,
) -> Result<Parsed, Vec<SyntaxError>> {
    let ast = grammar::term_grammar()
        .parse(input(source))
        .into_result()
        .map_err(|errors| syntax_errors(source, errors))?;
    let (parsed, errors) = parsed_sealed(Vec::new(), ast, environment, None, key::native(module));
    match errors.is_empty() {
        true => Ok(parsed),
        false => Err(errors),
    }
}

/// The name a line binds and what kind of item it is, when it is one item of a file and
/// nothing else.
pub fn item_of_line(source: &str) -> Option<(String, StatementKind)> {
    let file = grammar::file_grammar()
        .parse(input(source))
        .into_result()
        .ok()?;
    match (file.attributes.as_slice(), file.statements.as_slice()) {
        ([], [statement]) => {
            let name = statement.name().map_or("", |named| named.name.as_str());
            Some((name.to_owned(), statement.kind()))
        }
        _ => None,
    }
}

/// A file, its modules given by `host`: the root of its items (`root.rs`).
pub fn parse_file(
    source: &str,
    environment: &Environment,
    host: &Host,
) -> Result<Parsed, Vec<SyntaxError>> {
    let file = grammar::file_grammar()
        .parse(input(source))
        .into_result()
        .map_err(|errors| syntax_errors(source, errors))?;
    let (parsed, errors) = file_parsed(file, None, environment, host);
    match errors.is_empty() {
        true => Ok(parsed),
        false => Err(errors),
    }
}

/// `parse_file` going on past its errors, for an editor: the program as far as the grammar's
/// recovery keeps it, a name not bound and a value that did not parse each `!`, and every
/// error. `None` when the grammar keeps nothing of the file.
pub fn parse_file_recovering(
    source: &str,
    environment: &Environment,
    host: &Host,
) -> (Option<Parsed>, Vec<SyntaxError>) {
    let (file, errors) = grammar::file_grammar()
        .parse(input(source))
        .into_output_errors();
    let mut errors = syntax_errors(source, errors);
    let Some(file) = file else {
        return (None, errors);
    };
    let (parsed, more) = file_parsed(file, None, environment, host);
    errors.extend(more);
    (Some(parsed), errors)
}

/// A file followed by a term, as a prompt asks it: the term read at the end of the file, where
/// the file's definitions are in scope, and inside the function of its last given when it has
/// one; with every error. Every other way it is read as a file is.
pub fn parse_session(
    source: &str,
    environment: &Environment,
    host: &Host,
) -> (Option<Parsed>, Vec<SyntaxError>) {
    let (session, errors) = grammar::session_grammar()
        .parse(input(source))
        .into_output_errors();
    let mut errors = syntax_errors(source, errors);
    let Some((file, term)) = session else {
        return (None, errors);
    };
    let (parsed, more) = file_parsed(file, Some(term), environment, host);
    errors.extend(more);
    (Some(parsed), errors)
}

/// The attribute that leaves out the standard library's prelude.
const NO_STD: &str = "no_std";

/// The module of the standard library, and its prelude, which every file uses unless it says
/// `#![no_std]`, when the host serves it.
const STD: &str = "std";
const PRELUDE: &str = "prelude";

/// A file parsed: `private mod std; use std.prelude.*;` first unless it says `#![no_std]` or
/// the host has no standard library, then its items, as its root, ending in `result` when there
/// is one; the givens' types read off it. With every error.
fn file_parsed(
    file: grammar::File,
    result: Option<grammar::Ast>,
    environment: &Environment,
    host: &Host,
) -> (Parsed, Vec<SyntaxError>) {
    let mut errors = Vec::new();
    for attribute in &file.attributes {
        if !(attribute.inner && attribute.name == NO_STD) {
            errors.push(SyntaxError::UnknownAttribute {
                name: attribute.name.to_owned(),
                span: attribute.span.clone(),
            });
        }
    }
    let no_std = file.attributes.iter().any(|a| a.inner && a.name == NO_STD);
    let mut statements = Vec::new();
    if !no_std && host.names().iter().any(|name| name == STD) {
        statements.extend(prelude());
    }
    statements.extend(file.statements);
    let (root, givens) = root::root(statements, result);
    let (mut parsed, more) = parsed(Vec::new(), root, environment, Some(host));
    errors.extend(more);
    parsed.givens = given_types(&parsed, &givens);
    (parsed, errors)
}

/// `private mod std; use std.prelude.*;`, written nowhere.
fn prelude() -> [grammar::Statement; 2] {
    use grammar::{Ast, Binding, Named, Qualifier, Spanned, Statement};
    let nowhere = 0..0;
    let name = Named {
        name: STD.to_owned(),
        span: nowhere.clone(),
    };
    let module = Statement {
        binding: Binding::Mod {
            name,
            native: false,
        },
        qualifier: Qualifier::Private,
        whole: nowhere.clone(),
    };
    let std = Box::new(Ast::Name(STD.to_owned(), nowhere.clone()));
    let record = Spanned {
        ast: Ast::Get(std, PRELUDE.to_owned(), nowhere.clone()),
        span: nowhere.clone(),
    };
    let used = Statement {
        binding: Binding::UseAll { record },
        qualifier: Qualifier::Public,
        whole: nowhere,
    };
    [module, used]
}

fn resolved(
    statements: Vec<grammar::Statement>,
    body: grammar::Ast,
    environment: &Environment,
    host: Option<&Host>,
) -> Result<Parsed, Vec<SyntaxError>> {
    let (parsed, errors) = parsed(statements, body, environment, host);
    match errors.is_empty() {
        true => Ok(parsed),
        false => Err(errors),
    }
}

/// `statements`, then `body`, as one program, resolved. With every error.
fn parsed(
    statements: Vec<grammar::Statement>,
    body: grammar::Ast,
    environment: &Environment,
    host: Option<&Host>,
) -> (Parsed, Vec<SyntaxError>) {
    parsed_sealed(statements, body, environment, host, key::pending())
}

/// `parsed`, its `key` sealed by `seal`.
fn parsed_sealed(
    statements: Vec<grammar::Statement>,
    body: grammar::Ast,
    environment: &Environment,
    host: Option<&Host>,
    seal: nagelfluh_core::data::Seal,
) -> (Parsed, Vec<SyntaxError>) {
    let ast = grammar::definitions(statements, body);
    let resolved = resolve::resolve(&ast, environment, host, seal);
    let parsed = Parsed {
        program: resolved.program,
        givens: Vec::new(),
        places: resolved.places,
        scopes: resolved.scopes,
        read: resolved.read,
        warnings: resolved.warnings,
    };
    (parsed, resolved.errors)
}

/// The givens of a file with their types, read off its root: the domain of the function at
/// the end of each record, the next record being that function on something of its domain.
/// `!` for a type that is not to be had.
fn given_types(parsed: &Parsed, givens: &[root::Given]) -> Vec<Given> {
    if givens.is_empty() {
        return Vec::new();
    }
    let around: Vec<Value> = parsed.around().collect();
    let mut record = run(&parsed.program.without_places(), &around)
        .ok()
        .map(|ran| ran.value);
    givens
        .iter()
        .map(|given| {
            let function = record.as_ref().and_then(function_of);
            let domain = function.as_ref().and_then(|f| f.domain().ok());
            record = function.as_ref().and_then(result_type);
            Given {
                label: given.label.to_owned(),
                type_of: domain.map_or_else(Value::nothing, |domain| domain.shifted(1)),
                span: given.span.clone(),
            }
        })
        .collect()
}

/// The function at the end of a file's record: the record itself when it is a function.
fn function_of(record: &Value) -> Option<Value> {
    match record {
        Value::Pair(_, last) => function_of(last),
        function if function.is_function() => Some(function.clone()),
        _ => None,
    }
}

/// What `nf check` prints of a file checked: each given with its type, then each entry of its
/// record, those after its givens too, with its type; types written with `names`.
pub fn listing(parsed: &Parsed, root: &Value, names: &Names) -> Vec<String> {
    let givens = parsed.givens.iter().map(|given| {
        let type_of = print_type_with(&given.type_of, names);
        format!("given {} :: {type_of}", given.label)
    });
    let entries = entries(root).into_iter();
    let entries =
        entries.map(|(name, type_of)| format!("{name} :: {}", print_type_with(&type_of, names)));
    givens.chain(entries).collect()
}

/// The entries of a file's checked root, those after each given too: each record's labels
/// every value of it has, the next record being the function at its end on something of its
/// domain.
fn entries(root: &Value) -> Vec<(String, Value)> {
    let mut found = Vec::new();
    let mut current = Some(root.clone());
    while let Some(record) = current {
        let (labels, _) = record::labels_every_value_has(&record);
        for label in labels {
            if let Ok(value) = record.got(&Some(label.as_str().into())) {
                found.push((label, value));
            }
        }
        current = function_of(&record).as_ref().and_then(result_type);
    }
    found
}

/// What the checked root of a file with `givens` givens is after them: the function at the end
/// of each record on something of its domain, in turn. What a term at the end of such a file
/// is, the term being inside the function of the last given.
pub fn after_givens(root: &Value, givens: usize) -> Option<Value> {
    let mut current = root.clone();
    for _ in 0..givens {
        current = result_type(&function_of(&current)?)?;
    }
    Some(current)
}

/// The name of the entry that holds a file's result, by convention.
pub const MAIN: &str = "main";

/// The entry `main` of a file's record, when every value of the record has one.
pub fn main_of(record: &Value) -> Option<Value> {
    let (labels, _) = record::labels_every_value_has(record);
    if !labels.iter().any(|label| label == MAIN) {
        return None;
    }
    record.got(&Some(MAIN.into())).ok()
}

/// The type of `main` of a file's checked record, after its givens too: the record's `main`,
/// else that of the function at its end on something of its domain.
pub fn main_type_of(record: &Value) -> Option<Value> {
    let mut current = Some(record.clone());
    while let Some(record) = current {
        if let Some(main) = main_of(&record) {
            return Some(main);
        }
        current = function_of(&record).as_ref().and_then(result_type);
    }
    None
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

/// The grammar's errors in `source`, as syntax errors.
fn syntax_errors(source: &str, errors: Vec<Rich<lex::Token, SimpleSpan>>) -> Vec<SyntaxError> {
    errors
        .iter()
        .map(|error| syntax_error(source, error))
        .collect()
}

fn syntax_error(source: &str, error: &Rich<lex::Token, SimpleSpan>) -> SyntaxError {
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
            expected: closers_first(expected)
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", "),
            open: expected.iter().find_map(|pattern| match pattern {
                RichPattern::Token(closer) => open::left_open(source, error.span().start, closer),
                _ => None,
            }),
        },
    }
}

/// What was expected, as a person wants to read it: where something that closes is expected,
/// what came before it was whole, and the rest is only what could have gone on.
fn closers_first<'a, 'e>(
    expected: &'a [RichPattern<'e, lex::Token<'e>>],
) -> impl Iterator<Item = &'a RichPattern<'e, lex::Token<'e>>> {
    let closes = |pattern: &RichPattern<lex::Token>| match pattern {
        RichPattern::Token(token) => matches!(
            **token,
            lex::Token::Semicolon
                | lex::Token::Close
                | lex::Token::CloseBrace
                | lex::Token::CloseBracket
        ),
        _ => false,
    };
    let any_closes = expected.iter().any(closes);
    expected
        .iter()
        .filter(move |pattern| !any_closes || closes(pattern))
}
