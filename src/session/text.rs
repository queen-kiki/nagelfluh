//! The session as one file of text: the statements of the loaded file and of the prompt, `use`s
//! first as a file has them, then a `provide`. A statement is taken from its source as written.
//! Knows the outline of a source; nothing of running.

use crate::parse::outline;

/// A statement as written, with the name it binds.
#[derive(Clone, Debug, PartialEq)]
pub struct Statement {
    pub name: String,
    pub text: String,
    pub kind: StatementKind,
}

/// What a statement is. Closed: a file has these two.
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

/// The statements of `source`, in order, `use`s first; its `provide` is left out.
pub fn statements(source: &str) -> Vec<Statement> {
    let outline = outline(source);
    let uses = outline.uses.iter().map(|used| Statement {
        name: used.name.clone(),
        text: source[used.statement_span.clone()].to_owned(),
        kind: StatementKind::Use,
    });
    let definitions = outline.definitions.iter().map(|definition| Statement {
        name: definition.name.clone(),
        text: source[definition.statement_span.clone()].to_owned(),
        kind: StatementKind::Definition,
    });
    uses.chain(definitions).collect()
}

/// A line as one statement, a `use` or a definition, when it is one; else a term.
pub fn typed(line: &str) -> Typed {
    let outline = outline(line);
    let one = outline.uses.len() + outline.definitions.len() == 1;
    if !one || !outline.errors.is_empty() || outline.provided.is_some() {
        return Typed::Term(line.trim().trim_end_matches(';').to_owned());
    }
    match statements(line).pop() {
        Some(statement) => Typed::Statement(statement),
        None => Typed::Term(line.to_owned()),
    }
}

/// `statements`, `use`s before definitions, then `provide term;`.
pub fn file<'a>(statements: impl IntoIterator<Item = &'a Statement>, term: &str) -> String {
    format!("{}provide {term};\n", written(statements))
}

/// `statements`, `use`s before definitions, a line each.
pub fn written<'a>(statements: impl IntoIterator<Item = &'a Statement>) -> String {
    let (uses, definitions): (Vec<&Statement>, Vec<&Statement>) = statements
        .into_iter()
        .partition(|statement| statement.kind == StatementKind::Use);
    let lines = uses.iter().chain(&definitions);
    lines
        .map(|statement| format!("{}\n", statement.text))
        .collect()
}
