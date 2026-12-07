//! The session as one term: the statements of the loaded file and of the prompt as the
//! statements a term starts with, `mod`s and `use`s first, then the term asked about. A
//! statement is taken from its source as written; a file's `def` is read as a `let`. Knows the
//! outline of a source; nothing of running.

use crate::parse::{self, StatementKind as Kind, outline};

/// A statement as written, with the name it binds.
#[derive(Clone, Debug, PartialEq)]
pub struct Statement {
    pub name: String,
    pub text: String,
    pub kind: StatementKind,
}

/// What a statement is. Closed: a `mod` or a `use`, or a definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StatementKind {
    Use,
    Definition,
}

/// What a line typed at a prompt is.
#[derive(Clone, Debug, PartialEq)]
pub enum Typed {
    Statement(Statement),
    Term(String),
}

/// The statements of the file `source`, in order, `mod`s and `use`s first, each as a term
/// starts with it: no `private`, and a `def` as a `let`.
pub fn statements(source: &str) -> Vec<Statement> {
    let outline = outline(source);
    let uses = outline.uses.iter().map(|used| Statement {
        name: used.name.clone(),
        text: local(&source[used.statement_span.clone()]),
        kind: StatementKind::Use,
    });
    let definitions = outline.definitions.iter();
    let definitions = definitions.filter(|definition| definition.kind != Kind::Given);
    let definitions = definitions.map(|definition| Statement {
        name: definition.name.clone(),
        text: local(&source[definition.statement_span.clone()]),
        kind: StatementKind::Definition,
    });
    uses.chain(definitions).collect()
}

/// A file's statement as a term starts with it.
fn local(statement: &str) -> String {
    let statement = statement.strip_prefix("private ").unwrap_or(statement);
    match statement.strip_prefix("def ") {
        Some(rest) => format!("let {rest}"),
        None => statement.to_owned(),
    }
}

/// A line as one statement, a `let`, a `mod` or a `use`, when it is one; else a term.
pub fn typed(line: &str) -> Typed {
    let line = line.trim();
    match parse::statement_of_line(line) {
        Some((name, kind)) => Typed::Statement(Statement {
            name,
            text: line.to_owned(),
            kind: match kind {
                Kind::Let | Kind::Def => StatementKind::Definition,
                _ => StatementKind::Use,
            },
        }),
        None => Typed::Term(line.trim_end_matches(';').to_owned()),
    }
}

/// `statements`, `mod`s and `use`s before definitions, then `term`: one term.
pub fn file<'a>(statements: impl IntoIterator<Item = &'a Statement>, term: &str) -> String {
    format!("{}{term}\n", written(statements))
}

/// `statements`, `mod`s and `use`s before definitions, a line each.
pub fn written<'a>(statements: impl IntoIterator<Item = &'a Statement>) -> String {
    let (uses, definitions): (Vec<&Statement>, Vec<&Statement>) = statements
        .into_iter()
        .partition(|statement| statement.kind == StatementKind::Use);
    let lines = uses.iter().chain(&definitions);
    lines
        .map(|statement| format!("{}\n", statement.text))
        .collect()
}
