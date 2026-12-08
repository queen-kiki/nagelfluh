//! A file's root: the value a file is. A library file is the record of its declarations in
//! order, each `def` and each `mod` that is not `private`; a `given` makes the rest of the file
//! a function of it, `(x :: T) => ‹the record of the rest›`, an element of the record with no
//! label, so that the root applied to an argument is the record of the rest after it: each part
//! of a tuple applied is given the whole argument, and a box gives itself.
//! An entry is its name: every definition of it in scope at the end of its record (`scope.rs`).
//! A file with a term after it, as a prompt asks it, ends in that term in place of its last
//! record. Knows the syntax tree; nothing of programs.

use super::grammar::{Ast, Qualifier, Span, Statement, StatementKind, definitions};

/// A given: its name, and where the name is written.
#[derive(Debug, Clone)]
pub struct Given<'s> {
    pub label: &'s str,
    pub span: Span,
}

/// The root of a file of `statements`, ending in `result` in place of its last record when
/// there is one, and its givens in order.
pub fn root<'s>(
    statements: Vec<Statement<'s>>,
    result: Option<Ast<'s>>,
) -> (Ast<'s>, Vec<Given<'s>>) {
    let mut givens = Vec::new();
    let root = level(statements.into_iter(), result, &mut givens);
    (root, givens)
}

/// The statements up to the first given, around the record of their declarations, which ends
/// in the function the given makes of the rest; after the last given, around `result` when
/// there is one.
fn level<'s>(
    mut rest: std::vec::IntoIter<Statement<'s>>,
    result: Option<Ast<'s>>,
    givens: &mut Vec<Given<'s>>,
) -> Ast<'s> {
    let mut statements = Vec::new();
    let mut entries: Vec<(&'s str, Span)> = Vec::new();
    while let Some(statement) = rest.next() {
        if statement.kind == StatementKind::Given {
            let type_of = *statement.type_of.expect("a given has a type");
            givens.push(Given {
                label: statement.name,
                span: statement.span.clone(),
            });
            let function = Ast::Lambda {
                parameter: statement.name,
                domain: Some(Box::new(type_of)),
                body: Box::new(level(rest, result, givens)),
                span: statement.whole.clone(),
                domain_span: Some(statement.value_span.clone()),
                body_span: statement.whole.end..statement.whole.end,
            };
            return definitions(statements, record(entries, Some(function)));
        }
        let declared = matches!(statement.kind, StatementKind::Def | StatementKind::Mod);
        let public = statement.qualifier == Qualifier::Public;
        if declared && public && !entries.iter().any(|(name, _)| *name == statement.name) {
            entries.push((statement.name, statement.span.clone()));
        }
        statements.push(statement);
    }
    let last = result.unwrap_or_else(|| record(entries, None));
    definitions(statements, last)
}

/// The record of `entries`, each its name, and then `function` when there is one.
fn record<'s>(entries: Vec<(&'s str, Span)>, function: Option<Ast<'s>>) -> Ast<'s> {
    let fields = entries.into_iter().map(|(name, span)| {
        let value = Ast::Name(name, span.clone());
        Ast::Field {
            label: name,
            content: Box::new(value),
            span: span.clone(),
            content_span: span,
            bracketed: false,
        }
    });
    let mut parts: Vec<Ast<'s>> = fields.chain(function).collect();
    match parts.len() {
        1 => parts.remove(0),
        _ => Ast::Tuple(parts, true, Span::default()),
    }
}
