//! The grammar of the surface syntax, chumsky over the tokens of `lex.rs`, into an `Ast` whose
//! names are not resolved yet. Loosest first:
//!
//! ```text
//! file      := use* statement* "provide" term ";"?
//! use       := "native"? "use" name ";"
//! statement := name "=" term ";" | "open" term ";"
//! term      := statement* ascribed
//! ascribed  := sum ("::" sum)?
//! sum       := tuple ("|" tuple)*
//! tuple     := element ("," element)*
//! element   := name ":" arrow | arrow
//! arrow     := add ("->" arrow)?
//! add       := mul (("+" | "-") mul)*
//! mul       := unary (("*" | "/") unary)*
//! unary     := "-" unary | "lift" unary | app
//! app       := proj proj*
//! proj      := primary ("." index)*
//! index     := nat | name ("@" nat)?
//! primary   := number | text | name | "#" name | "!" | "(" ")" | "(" term ")" | "{" term? "}"
//!            | "Univ" nat | "given" primary | knob | "_"
//! knob      := "knob" "-"? number ("(" setting ("," setting)* ")")?
//! setting   := name ":" ("-"? number | text)
//!            | name "=>" body | "(" name "::" sum ")" "=>" body | "(" name "::" sum ")" "->" arrow
//! body      := statement* sum
//! ```
//!
//! `open t;` is a statement per label of `t`, `l = t.l;`, when `t` is a record written out or a
//! `given` of one; otherwise an error at `t`. After a dot `0.1` is two indices. Knows tokens; nothing of programs or the kernel. Over 300
//! lines: one grammar and the syntax tree it builds.

use std::ops::Range;

use chumsky::{input::ValueInput, prelude::*, recovery::skip_until};

use super::lex::Token;

pub type Span = Range<usize>;

/// The environment names the operators apply, with their spelling and binding (higher binds
/// tighter); `-a` is `NEGATION a` and binds as `UNARY_BINDING`.
pub const BINARY: [(&str, &str, u8); 4] = [
    ("add", "+", 1),
    ("sub", "-", 1),
    ("mul", "*", 2),
    ("div", "/", 2),
];
pub const NEGATION: &str = "neg";
pub const UNARY_BINDING: u8 = 3;

pub type Extra<'t, 's> = extra::Err<Rich<'t, Token<'s>, SimpleSpan>>;

/// `name = value;`: the span of the name, of the value, and of the whole statement to its
/// semicolon. A `use name;` is a statement whose value is `Ast::Use`, `native use name;` too.
#[derive(Debug, Clone)]
pub struct Statement<'s> {
    pub name: &'s str,
    pub span: Span,
    pub value: Ast<'s>,
    pub value_span: Span,
    pub whole: Span,
    /// Whether the statement is one label of an `open`; `whole` is then the `open`'s.
    pub opened: bool,
}

/// A file: its top-level statements, its `use` lines first, and what it provides, with the
/// span of the provided term and of the whole `provide` to its semicolon.
#[derive(Debug, Clone)]
pub struct File<'s> {
    pub statements: Vec<Statement<'s>>,
    pub provided: Option<Provided<'s>>,
}

/// `provide term;`.
#[derive(Debug, Clone)]
pub struct Provided<'s> {
    pub term: Ast<'s>,
    pub span: Span,
    pub whole: Span,
}

/// A parsed term, names unresolved. Spans are of the whole construct unless said otherwise.
#[derive(Debug, Clone)]
pub enum Ast<'s> {
    Number(f64),
    Text(String),
    Name(&'s str, Span),
    /// `#name`.
    Bare(&'s str),
    Nothing,
    Unit,
    Boxed(Option<Box<Ast<'s>>>),
    Universe(u32),
    Lift(Box<Ast<'s>>),
    Given(Box<Ast<'s>>, Span),
    /// The value of the module named so, from `use name;`; the span is the name's. Of
    /// `native use name;` the module's native side, whatever file is served under the name.
    Use(&'s str, Span, bool),
    /// `_`, an input not connected yet.
    Hole(Span),
    /// `knob 0.3 (max: 1.0)`: its value, the span of the value, and the settings of its
    /// control.
    Knob {
        value: f64,
        span: Span,
        settings: Vec<(&'s str, Setting)>,
    },
    /// `x => body` without a domain, `(x :: D) => body` with one.
    Lambda {
        parameter: &'s str,
        domain: Option<Box<Ast<'s>>>,
        body: Box<Ast<'s>>,
        span: Span,
    },
    /// `(x :: A) -> B`; `A -> B` has no parameter.
    Arrow {
        parameter: Option<&'s str>,
        domain: Box<Ast<'s>>,
        codomain: Box<Ast<'s>>,
        span: Span,
    },
    Apply(Box<Ast<'s>>, Box<Ast<'s>>, Span),
    /// The environment's `name` applied to the operands, one or a tuple of two; the span is
    /// the operator's.
    Operator(&'static str, Span, Vec<Ast<'s>>),
    Project(Box<Ast<'s>>, usize, Span),
    /// `t.l`, or `t.l@n` with a level.
    Get(Box<Ast<'s>>, &'s str, Option<u32>, Span),
    /// `l: e`.
    Field(&'s str, Box<Ast<'s>>, Span),
    Tuple(Vec<Ast<'s>>),
    Sum(Vec<Ast<'s>>),
    Ascribe(Box<Ast<'s>>, Box<Ast<'s>>, Span),
    Define(Box<Statement<'s>>, Box<Ast<'s>>),
}

/// A setting of a knob's control as written.
#[derive(Debug, Clone, PartialEq)]
pub enum Setting {
    Number(f64),
    Text(String),
}

/// What follows a dot.
#[derive(Clone)]
enum Step<'s> {
    Positions(Vec<usize>),
    Label(&'s str, Option<u32>),
}

/// The term, statement and `open` parsers, sharing their recursion.
pub type Parsers<'t, 's, I> = (
    Boxed<'t, 't, I, Ast<'s>, Extra<'t, 's>>,
    Boxed<'t, 't, I, Statement<'s>, Extra<'t, 's>>,
    Boxed<'t, 't, I, Vec<Statement<'s>>, Extra<'t, 's>>,
);

/// A whole term, to the end of the input.
pub fn term_grammar<'t, 's: 't, I>() -> impl Parser<'t, I, Ast<'s>, Extra<'t, 's>>
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    let (term, _, _) = parsers();
    term.then_ignore(end())
}

/// What a line at a prompt is: a definition that stays, or a term.
#[derive(Debug, Clone)]
pub enum Line<'s> {
    Definition(Statement<'s>),
    Term(Ast<'s>),
}

/// A line: one statement, or a term, to the end of the input.
pub fn line_grammar<'t, 's: 't, I>() -> impl Parser<'t, I, Line<'s>, Extra<'t, 's>>
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    let (term, statement, _) = parsers();
    choice((
        statement.then_ignore(end()).map(Line::Definition),
        term.then_ignore(end()).map(Line::Term),
    ))
}

/// A whole file, to the end of the input. It recovers from an error in a definition's value
/// by skipping to the definition's semicolon, and from a line that is no definition by
/// skipping to its semicolon, each an error and no statement; the definitions around it are
/// parsed as usual (what an editor needs of a file being edited).
pub fn file_grammar<'t, 's: 't, I>() -> impl Parser<'t, I, File<'s>, Extra<'t, 's>>
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    let (term, _, opened) = parsers();
    let name = select! { Token::Name(n) => n }.labelled("module name");
    let used = just(Token::Native)
        .or_not()
        .then_ignore(just(Token::Use))
        .then(name.map_with(|n, e| (n, span(e))))
        .then_ignore(just(Token::Semicolon))
        .map_with(|(native, (name, span)), e| Statement {
            name,
            span: span.clone(),
            value: Ast::Use(name, span.clone(), native.is_some()),
            value_span: span,
            whole: self::span(e),
            opened: false,
        });
    let skipped = any()
        .and_is(just(Token::Provide).not())
        .and_is(just(Token::Semicolon).not())
        .ignored();
    let recovered_value = term
        .clone()
        .map_with(|t, e| (t, span(e)))
        .recover_with(skip_until(
            skipped.clone(),
            just(Token::Semicolon).rewind().ignored(),
            || (Ast::Nothing, 0..0),
        ));
    let statement = name
        .map_with(|n, e| (n, span(e)))
        .then_ignore(just(Token::Assign))
        .then(recovered_value)
        .then_ignore(just(Token::Semicolon))
        .map_with(|((name, span), (value, value_span)), e| {
            vec![Statement {
                name,
                span,
                value,
                value_span,
                whole: self::span(e),
                opened: false,
            }]
        });
    let junk = skipped
        .repeated()
        .at_least(1)
        .then(just(Token::Semicolon))
        .validate(|_, e, emitter| {
            emitter.emit(Rich::custom(e.span(), "not a definition"));
            Vec::new()
        });
    let provided = just(Token::Provide)
        .ignore_then(term.map_with(|t, e| (t, span(e))))
        .then_ignore(just(Token::Semicolon).or_not())
        .map_with(|(term, span), e| Provided {
            term,
            span,
            whole: self::span(e),
        });
    used.repeated()
        .collect::<Vec<_>>()
        .then(
            choice((opened, statement, junk))
                .repeated()
                .collect::<Vec<_>>(),
        )
        .then(provided.or_not())
        .then_ignore(end())
        .map(|((mut statements, defined), provided)| {
            statements.extend(defined.into_iter().flatten());
            File {
                statements,
                provided,
            }
        })
}

/// Over 60 lines: one grammar, a rule or two per binding, read top to bottom as the table in
/// the module comment, bottom up.
fn parsers<'t, 's: 't, I>() -> Parsers<'t, 's, I>
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    let mut term = Recursive::declare();
    let mut sum = Recursive::declare();
    let mut arrow = Recursive::declare();
    let mut primary = Recursive::declare();

    let name = select! { Token::Name(n) => n }.labelled("name");
    let natural = select! { Token::Number(n) => n }
        .try_map(|n: &str, span| n.parse::<u32>().map_err(|_| natural_expected(span)))
        .labelled("natural number");
    let statement = name
        .map_with(|n, e| (n, span(e)))
        .then_ignore(just(Token::Assign))
        .then(term.clone().map_with(|t, e| (t, span(e))))
        .then_ignore(just(Token::Semicolon))
        .map_with(|((name, span), (value, value_span)), e| Statement {
            name,
            span,
            value,
            value_span,
            whole: self::span(e),
            opened: false,
        })
        .labelled("definition")
        .boxed();
    let opened = just(Token::OpenLabels)
        .ignore_then(term.clone().map_with(|t, e| (t, span(e))))
        .then_ignore(just(Token::Semicolon))
        .validate(|(opened, at), e, emitter| {
            let statements = opened_statements(opened, &at, &self::span(e));
            if statements.is_none() {
                emitter.emit(Rich::custom(at.into(), OPEN_LABELS_UNKNOWN));
            }
            statements.unwrap_or_default()
        })
        .labelled("open")
        .boxed();
    let statements = choice((opened.clone(), statement.clone().map(|s| vec![s])))
        .repeated()
        .collect::<Vec<Vec<_>>>()
        .map(|all| all.into_iter().flatten().collect::<Vec<_>>());
    let body = statements
        .clone()
        .then(sum.clone())
        .map(|(s, b)| definitions(s, b));
    let binder = name
        .then_ignore(just(Token::DoubleColon))
        .then(sum.clone())
        .delimited_by(just(Token::Open), just(Token::Close));

    let number = select! { Token::Number(n) => n }
        .try_map(|n: &str, span| {
            n.parse()
                .map(Ast::Number)
                .map_err(|_| Rich::custom(span, "not a number"))
        })
        .labelled("number");
    let text = select! { Token::Text(t) => Ast::Text(t) }.labelled("text");
    let given = just(Token::Given)
        .ignore_then(primary.clone())
        .map_with(|t, e| Ast::Given(Box::new(t), span(e)));
    let signed = just(Token::Minus)
        .or_not()
        .then(number)
        .map(|(minus, number)| match (minus, number) {
            (Some(_), Ast::Number(x)) => -x,
            (_, Ast::Number(x)) => x,
            _ => 0.0,
        });
    let setting = name.then_ignore(just(Token::Colon)).then(choice((
        signed.clone().map(Setting::Number),
        select! { Token::Text(t) => Setting::Text(t) },
    )));
    let settings = setting
        .separated_by(just(Token::Comma))
        .at_least(1)
        .collect::<Vec<_>>()
        .delimited_by(just(Token::Open), just(Token::Close));
    let knob = just(Token::Knob)
        .ignore_then(signed.map_with(|x, e| (x, span(e))))
        .then(settings.or_not())
        .map(|((value, span), settings)| Ast::Knob {
            value,
            span,
            settings: settings.unwrap_or_default(),
        });
    let universe = just(Token::Univ).ignore_then(natural).map(Ast::Universe);
    let bare = just(Token::Hash).ignore_then(name).map(Ast::Bare);
    let typed_lambda = binder
        .clone()
        .then_ignore(just(Token::FatArrow))
        .then(body.clone())
        .map_with(|((parameter, domain), body), e| Ast::Lambda {
            parameter,
            domain: Some(Box::new(domain)),
            body: Box::new(body),
            span: span(e),
        });
    let dependent_arrow = binder
        .then_ignore(just(Token::Arrow))
        .then(arrow.clone())
        .map_with(|((parameter, domain), codomain), e| Ast::Arrow {
            parameter: Some(parameter),
            domain: Box::new(domain),
            codomain: Box::new(codomain),
            span: span(e),
        });
    let lambda =
        name.then_ignore(just(Token::FatArrow))
            .then(body)
            .map_with(|(parameter, body), e| Ast::Lambda {
                parameter,
                domain: None,
                body: Box::new(body),
                span: span(e),
            });
    let named = name.map_with(|n, e| Ast::Name(n, span(e)));
    let unit = just(Token::Open).then(just(Token::Close)).to(Ast::Unit);
    let paren = term
        .clone()
        .delimited_by(just(Token::Open), just(Token::Close));
    let boxed = term
        .clone()
        .or_not()
        .delimited_by(just(Token::OpenBrace), just(Token::CloseBrace))
        .map(|t| Ast::Boxed(t.map(Box::new)));
    primary.define(
        choice((
            number,
            text,
            given,
            knob,
            just(Token::Hole).map_with(|_, e| Ast::Hole(span(e))),
            universe,
            bare,
            just(Token::Bang).to(Ast::Nothing),
            typed_lambda,
            dependent_arrow,
            lambda,
            named,
            unit,
            paren,
            boxed,
        ))
        .boxed(),
    );

    let positions = select! { Token::Number(n) => n }
        .try_map(|n: &str, span| positions(n).ok_or_else(|| natural_expected(span)))
        .labelled("position");
    let index = choice((
        positions.map(Step::Positions),
        name.then(just(Token::At).ignore_then(natural).or_not())
            .map(|(label, level)| Step::Label(label, level)),
    ));
    let proj = primary
        .foldl_with(
            just(Token::Dot).ignore_then(index).repeated(),
            |t, step, e| match step {
                Step::Positions(all) => all
                    .into_iter()
                    .fold(t, |t, i| Ast::Project(Box::new(t), i, span(e))),
                Step::Label(label, level) => Ast::Get(Box::new(t), label, level, span(e)),
            },
        )
        .boxed();
    let app = proj
        .clone()
        .foldl_with(proj.repeated(), |f, a, e| {
            Ast::Apply(Box::new(f), Box::new(a), span(e))
        })
        .boxed();
    let operator = |token, name: &'static str| just(token).map_with(move |_, e| (name, span(e)));
    let unary = recursive(|unary| {
        choice((
            operator(Token::Minus, NEGATION)
                .then(unary.clone())
                .map(|((name, at), a)| Ast::Operator(name, at, vec![a])),
            just(Token::Lift)
                .ignore_then(unary)
                .map(|a| Ast::Lift(Box::new(a))),
            app,
        ))
    })
    .boxed();
    let binary = |name: (&'static str, Span), a, b| Ast::Operator(name.0, name.1, vec![a, b]);
    let mul = unary
        .clone()
        .foldl(
            choice((
                operator(Token::Star, BINARY[2].0),
                operator(Token::Slash, BINARY[3].0),
            ))
            .then(unary)
            .repeated(),
            move |a, (op, b)| binary(op, a, b),
        )
        .boxed();
    let add = mul
        .clone()
        .foldl(
            choice((
                operator(Token::Plus, BINARY[0].0),
                operator(Token::Minus, BINARY[1].0),
            ))
            .then(mul)
            .repeated(),
            move |a, (op, b)| binary(op, a, b),
        )
        .boxed();
    arrow.define(
        add.then(just(Token::Arrow).ignore_then(arrow.clone()).or_not())
            .map_with(|(domain, codomain), e| match codomain {
                None => domain,
                Some(codomain) => Ast::Arrow {
                    parameter: None,
                    domain: Box::new(domain),
                    codomain: Box::new(codomain),
                    span: span(e),
                },
            })
            .boxed(),
    );
    let element = name
        .then_ignore(just(Token::Colon))
        .then(arrow.clone())
        .map_with(|(label, content), e| Ast::Field(label, Box::new(content), span(e)))
        .or(arrow);
    let tuple = element
        .separated_by(just(Token::Comma))
        .at_least(1)
        .collect::<Vec<_>>()
        .map(|parts| one_or(parts, Ast::Tuple));
    sum.define(
        tuple
            .separated_by(just(Token::Bar))
            .at_least(1)
            .collect::<Vec<_>>()
            .map(|parts| one_or(parts, Ast::Sum))
            .boxed(),
    );
    let ascribed = sum
        .clone()
        .then(just(Token::DoubleColon).ignore_then(sum.clone()).or_not())
        .map_with(|(t, type_of), e| match type_of {
            None => t,
            Some(type_of) => Ast::Ascribe(Box::new(t), Box::new(type_of), span(e)),
        });
    term.define(
        statements
            .then(ascribed)
            .map(|(s, b)| definitions(s, b))
            .boxed(),
    );
    (term.boxed(), statement, opened)
}

/// The error of an `open` whose term's labels are not written out.
pub const OPEN_LABELS_UNKNOWN: &str = "labels of the opened term unknown";

/// `l = t.l;` for each label of `t`, at `at`, in the `open` statement `whole`; none when `t`'s
/// labels are not written in it.
fn opened_statements<'s>(term: Ast<'s>, at: &Span, whole: &Span) -> Option<Vec<Statement<'s>>> {
    let labels = written_labels(&term)?;
    let statements = labels
        .into_iter()
        .map(|(label, span)| Statement {
            name: label,
            span,
            value: Ast::Get(Box::new(term.clone()), label, None, at.clone()),
            value_span: at.clone(),
            whole: whole.clone(),
            opened: true,
        })
        .collect();
    Some(statements)
}

/// The labels of a record written out, `(a: x, b: y)`, or of a `given` of one, each with the
/// span of the label.
pub fn written_labels<'s>(term: &Ast<'s>) -> Option<Vec<(&'s str, Span)>> {
    let label = |part: &Ast<'s>| match part {
        Ast::Field(label, _, span) => Some((*label, span.start..span.start + label.len())),
        _ => None,
    };
    match term {
        Ast::Given(inside, _) => written_labels(inside),
        Ast::Field(..) => Some(vec![label(term)?]),
        Ast::Tuple(parts) => parts.iter().map(label).collect(),
        _ => None,
    }
}

fn span<'t, 's: 't, 'b, I>(e: &mut chumsky::input::MapExtra<'t, 'b, I, Extra<'t, 's>>) -> Span
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    e.span().into_range()
}

fn natural_expected<'t, 's>(span: SimpleSpan) -> Rich<'t, Token<'s>, SimpleSpan> {
    Rich::custom(span, "natural number expected")
}

/// The positions a number after a dot stands for: `0` one, `0.1` two.
fn positions(number: &str) -> Option<Vec<usize>> {
    number.split('.').map(|i| i.parse().ok()).collect()
}

/// The one part itself, or several joined by `join`.
fn one_or<'s>(mut parts: Vec<Ast<'s>>, join: fn(Vec<Ast<'s>>) -> Ast<'s>) -> Ast<'s> {
    match parts.len() {
        1 => parts.remove(0),
        _ => join(parts),
    }
}

/// `statements` in front of `body`, the first outermost.
pub fn definitions<'s>(statements: Vec<Statement<'s>>, body: Ast<'s>) -> Ast<'s> {
    statements
        .into_iter()
        .rev()
        .fold(body, |body, s| Ast::Define(Box::new(s), Box::new(body)))
}
