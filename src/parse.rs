//! Surface syntax for the kernel's `Term`.
//!
//! ```text
//! term    := app ("," app)*          tuple if there is at least one comma
//! app     := proj proj*              application, left associative
//! proj    := primary ("." index)*    projection, left associative, binds tighter than application
//! index   := nat | name | "(" term ")"
//! primary := nat                     42
//!          | string                  "any text without a double quote"
//!          | name "=>" term          λ, the body reaches as far right as it can; "↦" works too
//!          | name                    must be bound by an enclosing λ
//!          | "(" ")"                 the empty tuple
//!          | "(" term ")"
//! ```
//!
//! So `f x.0, y` reads as `((f (x.0)), y)` and `x => x, 1` as `x => (x, 1)`. Parentheses only
//! group, there is no one-element tuple.
//!
//! logos lexes, chumsky parses into an `Ast`, `resolve` turns names into de Bruijn indices,
//! ariadne renders the errors.

use crate::kernel::{Apply, Int, Lam, Lit, Param, Project, Term, Tup};
use ariadne::{Label, Report, ReportKind, Source};
use chumsky::{
    input::{Stream, ValueInput},
    prelude::*,
};
use logos::Logos;

#[derive(Logos, Clone, Copy, PartialEq, Debug)]
#[logos(skip r"\s+")]
#[logos(skip(r"//[^\n]*", allow_greedy = true))]
enum Tok<'s> {
    // #[regex(r"def")]
    // Def(&'s str),
    #[regex(r"[A-Za-z_][A-Za-z0-9_]*")]
    Name(&'s str),
    /// One that does not fit an `i64` is a lexer error.
    #[regex(r"[0-9]+", |lex| lex.slice().parse::<i64>().ok())]
    Nat(i64),
    /// A string literal, without its quotes.
    #[regex(r#""[^"]*""#, |lex| { let s = lex.slice(); &s[1..s.len() - 1] })]
    Lit(&'s str),
    #[token("=>")]
    #[token("↦")]
    Arrow,
    // #[token("=")]
    // Assign,
    #[token("(")]
    Open,
    #[token(")")]
    Close,
    #[token(",")]
    Comma,
    #[token(".")]
    Dot,
    /// Stands in for anything the lexer could not match.
    Error,
}

impl std::fmt::Display for Tok<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Tok::Name(n) => write!(f, "{n}"),
            Tok::Nat(n) => write!(f, "{n}"),
            Tok::Lit(s) => write!(f, "\"{s}\""),
            Tok::Arrow => write!(f, "=>"),
            Tok::Open => write!(f, "("),
            Tok::Close => write!(f, ")"),
            Tok::Comma => write!(f, ","),
            Tok::Dot => write!(f, "."),
            Tok::Error => write!(f, "<error>"),
        }
    }
}

/// A parsed term with its names unresolved. A name keeps its span for error messages.
enum Ast<'s> {
    Name(&'s str, SimpleSpan),
    Nat(i64),
    Lit(&'s str),
    Lam(&'s str, Box<Ast<'s>>),
    App(Box<Ast<'s>>, Box<Ast<'s>>),
    Tup(Vec<Ast<'s>>),
    Proj(Box<Ast<'s>>, Box<Ast<'s>>),
}

impl<'s> Ast<'s> {
    fn name(x: &'s str, span: SimpleSpan) -> Self {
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

    fn proj(tuple: Self, index: Self) -> Self {
        Ast::Proj(Box::new(tuple), Box::new(index))
    }
}

fn grammar<'t, 's: 't, I>() -> impl Parser<'t, I, Ast<'s>, extra::Err<Rich<'t, Tok<'s>>>>
where
    I: ValueInput<'t, Token = Tok<'s>, Span = SimpleSpan>,
{


    
    
    recursive(|term| {

       //let def = select! {Tok::Def}

        let ident = select! { Tok::Name(n) => n }.labelled("name");

        let name = ident.map_with(|n, e| Ast::name(n, e.span()));

        let nat = select! { Tok::Nat(n) => Ast::Nat(n) }.labelled("number");

        let lit = select! { Tok::Lit(s) => Ast::Lit(s) }.labelled("string");

        let lam = ident
            .then_ignore(just(Tok::Arrow))
            .then(term.clone())
            .map(|(x, body)| Ast::lam(x, body))
            .labelled("lambda");

        let unit = just(Tok::Open)
            .then(just(Tok::Close))
            .map(|_| Ast::tup(Vec::new()));

        let paren = term.clone().delimited_by(just(Tok::Open), just(Tok::Close));

        // `lam` goes before `name` and `unit` before `paren`: both pairs start with the same
        // token, and `choice` takes the first alternative that succeeds.
        let primary = choice((nat.clone(), lit, lam, name.clone(), unit, paren.clone()));

        // No `lam` here, its body would swallow the rest of the line: `t.i => i x`.
        let index = choice((nat, name, paren));

        let proj = primary.foldl(just(Tok::Dot).ignore_then(index).repeated(), Ast::proj);

        let app = proj.clone().foldl(proj.repeated(), Ast::app);

        app.separated_by(just(Tok::Comma))
            .at_least(1)
            .collect()
            .map(|mut c: Vec<Ast>| {
                if c.len() == 1 {
                    c.remove(0)
                } else {
                    Ast::tup(c)
                }
            })
    })
}

pub fn parse(src: &str) -> Result<Option<Term>, String> {
    let tokens = Tok::lexer(src)
        .spanned()
        .map(|(tok, span)| (tok.unwrap_or(Tok::Error), SimpleSpan::from(span)));
    let input = Stream::from_iter(tokens).map((src.len()..src.len()).into(), |x| x);

    grammar()
        .or_not()
        .parse(input)
        .into_result()
        .map_err(|errs| report(src, errs.iter().map(|e| (*e.span(), e.to_string()))))?
        .map(|ast| {
            resolve(&ast, &mut Vec::new()).map_err(|span| report(src, [(span, "unbound name".to_string())]))
        }).transpose()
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

/// Turns names into de Bruijn indices. `scope` holds the enclosing binders, innermost last. An
/// unbound name is an error, returned as its span.
fn resolve<'s>(ast: &Ast<'s>, scope: &mut Vec<&'s str>) -> Result<Term, SimpleSpan> {
    Ok(match ast {
        Ast::Name(n, span) => match scope.iter().rev().position(|b| b == n) {
            Some(i) => Term::new(Param(i as i32), ()),
            None => return Err(*span),
        },
        Ast::Nat(n) => Term::new(Int(*n), ()),
        Ast::Lit(s) => Term::new(Lit(s.to_string()), ()),
        Ast::Lam(x, body) => {
            scope.push(*x);
            let body = resolve(body, scope);
            scope.pop();
            Term::new(Lam, body?)
        }
        Ast::App(l, r) => Term::new(Apply::default(), (resolve(l, scope)?, [resolve(r, scope)?])),
        Ast::Tup(c) => Term::new(
            Tup,
            c.iter()
                .map(|c| resolve(c, scope))
                .collect::<Result<Vec<_>, SimpleSpan>>()?,
        ),
        Ast::Proj(l, r) => Term::new(
            Project::default(),
            (resolve(l, scope)?, [resolve(r, scope)?]),
        ),
    })
}
