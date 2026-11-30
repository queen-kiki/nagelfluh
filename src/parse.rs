//! Minimal surface syntax for `Term`, the input language shared by the reference and the rewrite.
//!
//!     term   := name "=>" term      λ, the body reaches as far right as it can
//!             | atomic atomic*      application, left associative
//!     atomic := name | "(" term ")"
//!
//! logos lexes, chumsky parses into an `Ast` that still has names, `resolve` turns names into
//! de Bruijn indices, ariadne renders the errors.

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
    #[token(",")]
    Comma,
    Error,
}

impl std::fmt::Display for Tok<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Tok::Name(n) => write!(f, "{n}"),
            Tok::Arrow => write!(f, "=>"),
            Tok::Open => write!(f, "("),
            Tok::Close => write!(f, ")"),
            Tok::Comma => write!(f, ","),
            Tok::Error => write!(f, "<error>"),
        }
    }
}

/// The parsed shape, names not yet resolved. Spans are kept for error messages.
enum Ast<'s> {
    Name(&'s str, SimpleSpan),
    Lam(&'s str, Box<Ast<'s>>),
    App(Box<Ast<'s>>, Box<Ast<'s>>),
    // Tuples are not parsed yet, see `resolve`.
    #[allow(dead_code)]
    Tup(Vec<Ast<'s>>),
}

impl<'s> Ast<'s> {
    fn name(x: &'s str, span: SimpleSpan) ->Self {
        Ast::Name(x, span)
    }

    fn lam(x: &'s str, body: Self) -> Self {
        Ast::Lam(x, Box::new(body))
    }

    fn app(f: Self, a: Self) -> Self {
        Ast::App(Box::new(f), Box::new(a))
    }

    fn tup(c: Vec<Self>) -> Self {
       Ast::Tup(c)
    } 

    fn get_name(&self) -> Option<&'s str> {
        if let &Self::Name(x,_) = self {
            Some(x)
        } else {
            None
        }
    }
}

fn grammar<'t, 's: 't, I>() -> impl Parser<'t, I, Ast<'s>, extra::Err<Rich<'t, Tok<'s>>>>
where
    I: ValueInput<'t, Token = Tok<'s>, Span = SimpleSpan>,
{

    recursive(|term| {

        let name = select! { Tok::Name(n) = e => Ast::name(n, e.span()) }.labelled("name");

        
        let lam = name
            .then_ignore(just(Tok::Arrow))
            .then(term.clone())
            .map(|(x, body)| Ast::lam(x.get_name().expect("panic: lambda parsed with non-name param"), body)).labelled("lambda");

        
        let paren = term.clone().delimited_by(just(Tok::Open), just(Tok::Close));

        // pair of parens '(<term>)'
        let atom = choice((lam, name, paren));

        let app = atom.clone().foldl(atom.clone().repeated(), Ast::app);

        let tup = app.separated_by(just(Tok::Comma)).at_least(1).collect().map(|c: Vec<Ast>| {
            if c.len() > 1 {
                Ast::tup(c)
            } else {
                c.into_iter().next().unwrap()
            }
        });

        tup
    })
}

pub fn parse(src: &str) -> Result<Term, String> {
    let tokens = Tok::lexer(src)
        .spanned()
        .map(|(tok, span)| (tok.unwrap_or(Tok::Error), SimpleSpan::from(span)));
    let input = Stream::from_iter(tokens).map((src.len()..src.len()).into(), |x| x);

    let ast = grammar().parse(input).into_result().map_err(|errs| {
        report(
            src,
            errs.iter().map(|e| (*e.span(), e.to_string())),
        )
    })?;
    resolve(&ast, &mut Vec::new()).map_err(|span| {
        report(
            src,
            [(span, "unbound name: only one-letter names may be free".to_string())],
        )
    })
}

fn report(src: &str, errors: impl IntoIterator<Item = (SimpleSpan, String)>) -> String {
    let mut out = Vec::new();
    for (span, msg) in errors {
        Report::build(ReportKind::Error, span.into_range())
            .with_message(&msg)
            .with_label(Label::new(span.into_range()).with_message(&msg))
            .finish()
            .write(Source::from(src), &mut out)
            .unwrap();
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// `scope` holds the binders around this point, innermost last.
fn resolve<'s>(ast: &Ast<'s>, scope: &mut Vec<&'s str>) -> Result<Term, SimpleSpan> {
    Ok(match ast {
        Ast::Name(n, span) => match scope.iter().rev().position(|b| b == n) {
            Some(i) => Term::param(i as i32),
            None => match n.as_bytes() {
                [c] => Term::atom(*c as char),
                _ => return Err(*span),
            },
        },
        Ast::Lam(x, body) => {
            scope.push(*x);
            let body = resolve(body, scope);
            scope.pop();
            Term::function(body?)
        }
        Ast::App(l, r) => Term::apply(resolve(l, scope)?, resolve(r, scope)?),
        Ast::Tup(c) => Term::tuple(c.iter().flat_map(|c| resolve(c, scope)).collect()),
    })
}
