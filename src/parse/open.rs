//! Which bracket is left open where a closing one is expected. The innermost one still open is
//! certain but often not the one forgotten: a bracket closed too late takes the closing one
//! meant for a bracket around it. So the closing bracket of a pair written over several lines,
//! on a line indented less than the line its pair opens on, is taken as meant for an outer
//! bracket, and the bracket it closes as the one forgotten. Knows tokens and lines; nothing of
//! the grammar.

use super::{Span, lex::Token};

/// A bracket left open, and whether that is read from indentation, a guess, rather than from
/// the brackets alone.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Open {
    pub span: Span,
    pub by_indentation: bool,
}

/// The bracket of the kind `closer` closes left open at `at` in `source`.
pub(super) fn left_open(source: &str, at: usize, closer: &Token) -> Option<Open> {
    let opener = opener_of(closer)?;
    let mut open: Vec<(Token, Span)> = Vec::new();
    // Each pair closed before `at`: its opening bracket, where that is, where it is closed.
    let mut closed: Vec<(Token, Span, Span)> = Vec::new();
    for (token, span) in super::lex::tokens(source).take_while(|(_, span)| span.start < at) {
        if closer_of(&token).is_some() {
            open.push((token, span));
        } else if let Some(opens) = opener_of(&token)
            && let Some((last, opened)) = open.pop_if(|(last, _)| *last == opens)
        {
            closed.push((last, opened, span));
        }
    }
    let (_, innermost) = open.iter().rev().find(|(token, _)| *token == opener)?;
    let forgotten = closed.iter().find(|(token, opened, closing)| {
        *token == opener
            && opened.start > innermost.start
            && line_of(source, opened.start) != line_of(source, closing.start)
            && indentation(source, closing.start) < indentation(source, opened.start)
    });
    Some(match forgotten {
        Some((_, opened, _)) => Open {
            span: opened.clone(),
            by_indentation: true,
        },
        None => Open {
            span: innermost.clone(),
            by_indentation: false,
        },
    })
}

/// The bracket `closer` closes, when it closes one.
fn opener_of(closer: &Token) -> Option<Token<'static>> {
    match closer {
        Token::Close => Some(Token::Open),
        Token::CloseBrace => Some(Token::OpenBrace),
        Token::CloseBracket => Some(Token::OpenBracket),
        _ => None,
    }
}

/// The bracket that closes `opener`, when it opens one.
fn closer_of(opener: &Token) -> Option<Token<'static>> {
    match opener {
        Token::Open => Some(Token::Close),
        Token::OpenBrace => Some(Token::CloseBrace),
        Token::OpenBracket => Some(Token::CloseBracket),
        _ => None,
    }
}

/// Which line `at` is on, counted from 0.
fn line_of(source: &str, at: usize) -> usize {
    source[..at].matches('\n').count()
}

/// How far the line `at` is on is indented.
fn indentation(source: &str, at: usize) -> usize {
    let start = source[..at].rfind('\n').map_or(0, |newline| newline + 1);
    let line = &source[start..];
    line.len() - line.trim_start_matches([' ', '\t']).len()
}
