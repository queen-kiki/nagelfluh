//! The session as one file: the loaded file as it is written, then the items typed at the
//! prompt as they are written, in the order typed; a term asked about is read at its end
//! (`parse_session`). An item typed is what a file has: `def`, `given`, `mod`, `use`. Knows the
//! grammar of an item; nothing of running.

use crate::parse::{StatementKind as Kind, item_of_line};

/// An item typed at the prompt as written, with the name it binds.
#[derive(Clone, Debug, PartialEq)]
pub struct Statement {
    pub name: String,
    pub text: String,
    pub kind: StatementKind,
}

/// What a statement is. Closed: a `mod` or a `use`, or a definition or a given.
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

/// A line as one item of a file, when it is one; else a term.
pub fn typed(line: &str) -> Typed {
    let line = line.trim();
    match item_of_line(line) {
        Some((name, kind)) => Typed::Statement(Statement {
            name,
            text: line.to_owned(),
            kind: match kind {
                Kind::Def | Kind::Given => StatementKind::Definition,
                _ => StatementKind::Use,
            },
        }),
        None => Typed::Term(line.trim_end_matches(';').to_owned()),
    }
}

/// The loaded file's source, then `statements`, a line each: the session as a file.
pub fn file<'a>(loaded: &str, statements: impl IntoIterator<Item = &'a Statement>) -> String {
    let mut text = loaded.to_owned();
    if !text.is_empty() && !text.ends_with('\n') {
        text.push('\n');
    }
    for statement in statements {
        text.push_str(&statement.text);
        text.push('\n');
    }
    text
}
