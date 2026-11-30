//! Minimal surface syntax for `Term`, the shared input language of the reference and the rewrite.
//!
//!     term   := name "=>" term     λ, the body reaches as far right as it can
//!             | atomic atomic*     application, left associative
//!     atomic := name | "(" term ")"
//!
//! A bound name becomes a de Bruijn `Param`, an unbound one-letter name an `Atom`.
//! logos lexes, chumsky parses, ariadne renders the errors.

use super::kernel::Term;
use ariadne::{Label, Report, ReportKind, Source};
use chumsky::{
    input::{Stream, ValueInput},
    prelude::*,
};
use logos::Logos;

#[derive(Logos, Clone, Copy, PartialEq, Debug)]
#[logos(skip r"\s+")]
enum Tok<'s> {
    #[regex(r"[A-Za-z_][A-Za-z0-9_]*")]
    Name(&'s str),
    #[token("=>")]
    Arrow,
    #[token("(")]
    Open,
    #[token(")")]
    Close,
    Error,
}

/// Names still unresolved, with their span for error messages.
enum Ast<'s> {
    Name(&'s str, SimpleSpan),
    Lam(&'s str, Box<Ast<'s>>),
    App(Box<Ast<'s>>, Box<Ast<'s>>),
}

fn grammar<'t, 's: 't, I>() -> impl Parser<'t, I, Ast<'s>, extra::Err<Rich<'t, Tok<'s>>>>
where
    I: ValueInput<'t, Token = Tok<'s>, Span = SimpleSpan>,
{
    let name = select! { Tok::Name(n) => n };
    recursive(|term| {
        let atomic = name
            .map_with(|n, e| Ast::Name(n, e.span()))
            .or(term.clone().delimited_by(just(Tok::Open), just(Tok::Close)));
        let app = atomic
            .clone()
            .foldl(atomic.repeated(), |l, r| Ast::App(Box::new(l), Box::new(r)));
        let lam = name
            .then_ignore(just(Tok::Arrow))
            .then(term)
            .map(|(x, body)| Ast::Lam(x, Box::new(body)));
        lam.or(app)
    })
}

pub fn parse(src: &str) -> Result<Term, String> {
    let tokens = Tok::lexer(src)
        .spanned()
        .map(|(t, span)| (t.unwrap_or(Tok::Error), SimpleSpan::from(span)));
    let input = Stream::from_iter(tokens).map((0..src.len()).into(), |x| x);

    let errors: Vec<(SimpleSpan, String)> = match grammar().parse(input).into_result() {
        Ok(ast) => match resolve(&ast, &mut Vec::new()) {
            Ok(term) => return Ok(term),
            Err(span) => vec![(span, "unbound name: only one-letter atoms may be free".into())],
        },
        Err(errs) => errs.into_iter().map(|e| (*e.span(), e.map_token(|t| format!("{t:?}")).to_string())).collect(),
    };
    let mut out = Vec::new();
    for (span, msg) in errors {
        Report::build(ReportKind::Error, span.into_range())
            .with_message(&msg)
            .with_label(Label::new(span.into_range()).with_message(msg))
            .finish()
            .write(Source::from(src), &mut out)
            .unwrap();
    }
    Err(String::from_utf8_lossy(&out).into_owned())
}

/// `scope` holds the binders around this point, innermost last.
fn resolve<'s>(ast: &Ast<'s>, scope: &mut Vec<&'s str>) -> Result<Term, SimpleSpan> {
    Ok(match ast {
        Ast::Name(n, span) => match scope.iter().rev().position(|b| b == n) {
            Some(i) => Term::Param(i as i32),
            None if n.len() == 1 => Term::Atom(n.chars().next().unwrap()),
            None => return Err(*span),
        },
        Ast::Lam(x, body) => {
            scope.push(x);
            let body = resolve(body, scope);
            scope.pop();
            Term::Function { body: Box::new(body?) }
        }
        Ast::App(l, r) => Term::Apply {
            l: Box::new(resolve(l, scope)?),
            r: Box::new(resolve(r, scope)?),
        },
    })
}
