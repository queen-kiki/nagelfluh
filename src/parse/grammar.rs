//! The grammar of the surface syntax, chumsky over the tokens of `lex.rs`, into an `Ast` whose
//! names are not resolved yet. Loosest first:
//!
//! ```text
//! file      := use* statement* "provide" term ";"?
//! use       := "native"? "use" name ";"
//! statement := ("private" | "intrinsic")? name "=" term ";"
//! term      := statement* ascribed
//! ascribed  := sum ("::" sum)?
//! sum       := meet ("|" meet)*
//! meet      := tuple ("&" tuple)*
//! tuple     := element ("," element)*
//! element   := name ":" arrow | arrow
//! arrow     := add ("->" arrow)?
//! add       := mul (("+" | "-") mul)*
//! mul       := unary (("*" | "/") unary | "*")*
//! unary     := "-" unary | "lift" unary | "lower" unary | app
//! app       := proj proj*
//! proj      := primary ("." index)*
//! index     := nat | name
//! primary   := atom level? | name level? | "!" | "(" ")" | "(" term ")" | "{" term? "}"
//!            | "given" proj | lambda | "μ" name "." body
//! atom      := number | text | "#" name
//! level     := "@" "-"? nat
//! lambda    := name "=>" body | "(" name "::" sum ")" "=>" body | "(" name "::" sum ")" "->" arrow
//! body      := statement* sum
//! ```
//!
//! After a dot `0.1` is two indices. `unbox a` and `fold f a` are written as applications; the
//! names are the formers' (`resolve.rs`). The spelling and the binding are the SPEC's "How a
//! term is written". Knows tokens; nothing of programs or the core. Over 300 lines: one grammar
//! and the syntax tree it builds.

use std::{borrow::Cow, ops::Range};

use chumsky::{input::ValueInput, prelude::*, recovery::skip_until};

use super::{REPETITION, lex::Token};

pub type Span = Range<usize>;

/// The level a name, a number or a text is written on.
pub type Level = i64;

/// The environment names the operators apply, with their spelling and binding (higher binds
/// tighter); `-a` is `NEGATION a` and binds as `UNARY_BINDING`.
pub const BINARY: [(&str, &str, u8); 4] = [
    ("add", "+", 1),
    ("sub", "-", 1),
    ("mul", "*", 2),
    ("div", "/", 2),
];
pub const NEGATION: &str = "neg";

/// The parameter of the function `e :: T` applies to `e`: `(x :: T) => x`, under a name no
/// program can write.
pub const ASCRIBED: &str = "__ascribe";

pub type Extra<'t, 's> = extra::Err<Rich<'t, Token<'s>, SimpleSpan>>;

/// Visibility / role qualifier on a definition. Closed set.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Qualifier {
    #[default]
    Public,
    /// Usable in its file, not offered to users of the module.
    Private,
    /// A native primitive the module's own definitions build on; not offered in completions.
    Intrinsic,
}

/// `name = value;`: the span of the name, of the value, and of the whole statement to its
/// semicolon. A `use name;` is a statement whose value is `Ast::Use`, `native use name;` too.
#[derive(Debug, Clone)]
pub struct Statement<'s> {
    pub name: &'s str,
    pub span: Span,
    pub value: Ast<'s>,
    pub value_span: Span,
    pub whole: Span,
    pub qualifier: Qualifier,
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
    /// A number, its level, written `@n` after it when not 0, how it is written, and where,
    /// without the level.
    Number(f64, Level, Cow<'s, str>, Span),
    /// A text, its escapes resolved, its level, and where it is written, without the level.
    Text(String, Level, Span),
    Name(&'s str, Span),
    /// `name@n`: one of the core's families of atoms on level n.
    Levelled(&'s str, Level, Span),
    /// `#name`, or `#name@n` with a level.
    Bare(&'s str, Level),
    Boxed(Box<Ast<'s>>),
    Lift(Box<Ast<'s>>),
    Lower(Box<Ast<'s>>),
    /// `μ name. body`, the span of the whole.
    Mu(&'s str, Box<Ast<'s>>, Span),
    Given(Box<Ast<'s>>, Span),
    /// The value of the module named so, from `use name;`; the span is the name's. Of
    /// `native use name;` the module's native side, whatever file is served under the name.
    Use(&'s str, Span, bool),
    /// `x => body`, `(x :: D) => body`, or desugared `A -> B` / `(x :: A) -> B`, which are
    /// `arrow`s, with the lift of the written domain; `domain_span` where the domain is written.
    Lambda {
        parameter: &'s str,
        domain: Option<Box<Ast<'s>>>,
        body: Box<Ast<'s>>,
        span: Span,
        arrow: bool,
        domain_span: Option<Span>,
    },
    Apply(Box<Ast<'s>>, Box<Ast<'s>>, Span),
    /// The environment's `name` applied to the operands, one or a tuple of two; the span is
    /// the operator's.
    Operator(&'static str, Span, Vec<Ast<'s>>),
    Project(Box<Ast<'s>>, usize, Span),
    /// `t.l`
    Get(Box<Ast<'s>>, &'s str, Span),
    /// `l: e`, and whether it is written in parentheses of its own.
    Field(&'s str, Box<Ast<'s>>, Span, bool),
    /// The parts, and whether they are written in parentheses.
    Tuple(Vec<Ast<'s>>, bool),
    Sum(Vec<Ast<'s>>),
    /// `a & b`
    Meet(Vec<Ast<'s>>),
    Define(Box<Statement<'s>>, Box<Ast<'s>>),
}

/// What follows a dot.
#[derive(Clone)]
enum Step<'s> {
    Positions(Vec<usize>),
    Label(&'s str),
}

/// The term and statement parsers, sharing their recursion.
pub type Parsers<'t, 's, I> = (
    Boxed<'t, 't, I, Ast<'s>, Extra<'t, 's>>,
    Boxed<'t, 't, I, Statement<'s>, Extra<'t, 's>>,
);

/// A whole term, to the end of the input.
pub fn term_grammar<'t, 's: 't, I>() -> impl Parser<'t, I, Ast<'s>, Extra<'t, 's>>
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    let (term, _) = parsers();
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
    let (term, statement) = parsers();
    choice((
        statement.then_ignore(end()).map(Line::Definition),
        term.then_ignore(end()).map(Line::Term),
    ))
}

/// A whole file, to the end of the input. It recovers from an error in a definition's value
/// by skipping to the definition's semicolon, and from a line that is no definition by
/// skipping to its semicolon, each an error and no statement; the definitions around it are
/// parsed as usual (what an editor needs of a file being edited). Over 60 lines: one
/// parser per kind of statement, with its recovery.
pub fn file_grammar<'t, 's: 't, I>() -> impl Parser<'t, I, File<'s>, Extra<'t, 's>>
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    let (term, _) = parsers();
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
            qualifier: Qualifier::Public,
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
            || (Ast::Sum(Vec::new()), 0..0),
        ));
    let qualifier = choice((
        just(Token::Private).to(Qualifier::Private),
        just(Token::Intrinsic).to(Qualifier::Intrinsic),
    ))
    .or_not()
    .map(Option::unwrap_or_default);
    let statement = qualifier
        .then(name.map_with(|n, e| (n, span(e))))
        .then_ignore(just(Token::Assign))
        .then(recovered_value)
        .then_ignore(just(Token::Semicolon))
        .map_with(|((qualifier, (name, span)), (value, value_span)), e| {
            vec![Statement {
                name,
                span,
                value,
                value_span,
                whole: self::span(e),
                qualifier,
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
        .then(choice((statement, junk)).repeated().collect::<Vec<_>>())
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
    let mut proj = Recursive::declare();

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
            qualifier: Qualifier::Public,
        })
        .labelled("definition")
        .boxed();
    let statements = statement.clone().repeated().collect::<Vec<_>>();
    let body = statements
        .clone()
        .then(sum.clone())
        .map(|(s, b)| definitions(s, b));
    let binder = name
        .then_ignore(just(Token::DoubleColon))
        .then(sum.clone().map_with(|domain, e| (domain, span(e))))
        .delimited_by(just(Token::Open), just(Token::Close));

    // Every atom written out may be followed by `@n`, its level; `@-n` is below level 0.
    let level_number = just(Token::Minus)
        .or_not()
        .then(natural)
        .map(|(below, n)| match below {
            Some(_) => -Level::from(n),
            None => Level::from(n),
        });
    let written_level = just(Token::At).ignore_then(level_number);
    let level = written_level
        .clone()
        .or_not()
        .map(Option::unwrap_or_default);
    let number = select! { Token::Number(n) => n }
        .try_map(|n: &str, span| {
            n.parse::<f64>()
                .map(|x| (x, n))
                .map_err(|_| Rich::custom(span, "not a number"))
        })
        .map_with(|written, e| (written, span(e)))
        .labelled("number")
        .then(level.clone())
        .map(|(((x, n), at), level)| Ast::Number(x, level, Cow::Borrowed(n), at));
    let text = select! { Token::Text(t) => t }
        .map_with(|t, e| (t, span(e)))
        .labelled("text")
        .then(level.clone())
        .map(|((t, written), level)| Ast::Text(t, level, written));
    let given = just(Token::Given)
        .ignore_then(proj.clone())
        .map_with(|t, e| Ast::Given(Box::new(t), span(e)));
    let bare = just(Token::Hash)
        .ignore_then(name)
        .then(level)
        .map(|(name, level)| Ast::Bare(name, level));
    let typed_lambda = binder
        .clone()
        .then_ignore(just(Token::FatArrow))
        .then(body.clone())
        .map_with(|((parameter, (domain, at)), body), e| Ast::Lambda {
            parameter,
            domain: Some(Box::new(domain)),
            body: Box::new(body),
            span: span(e),
            arrow: false,
            domain_span: Some(at),
        });
    let dependent_arrow = binder
        .then_ignore(just(Token::Arrow))
        .then(arrow.clone())
        .map_with(|((parameter, (domain, at)), body), e| Ast::Lambda {
            parameter,
            domain: Some(Box::new(Ast::Lift(Box::new(domain)))),
            body: Box::new(body),
            span: span(e),
            arrow: true,
            domain_span: Some(at),
        });
    let lambda = name
        .then_ignore(just(Token::FatArrow))
        .then(body.clone())
        .map_with(|(parameter, body), e| Ast::Lambda {
            parameter,
            domain: None,
            body: Box::new(body),
            span: span(e),
            arrow: false,
            domain_span: None,
        });
    let recursive_type = just(Token::Mu)
        .ignore_then(name)
        .then_ignore(just(Token::Dot))
        .then(body.clone())
        .map_with(|(name, body), e| Ast::Mu(name, Box::new(body), span(e)));
    let named = name
        .then(written_level.or_not())
        .map_with(|(n, level), e| match level {
            None => Ast::Name(n, span(e)),
            Some(level) => Ast::Levelled(n, level, span(e)),
        });
    let unit = just(Token::Open)
        .then(just(Token::Close))
        .map(|_| Ast::Tuple(Vec::new(), true));
    let paren = term
        .clone()
        .delimited_by(just(Token::Open), just(Token::Close))
        .map(parenthesized);
    let boxed = term
        .clone()
        .or_not()
        .delimited_by(just(Token::OpenBrace), just(Token::CloseBrace))
        .map(|t| Ast::Boxed(Box::new(t.unwrap_or_else(|| Ast::Tuple(Vec::new(), false)))));
    primary.define(
        choice((
            number,
            text,
            given,
            bare,
            just(Token::Bang).map(|_| Ast::Sum(Vec::new())),
            typed_lambda,
            dependent_arrow,
            lambda,
            recursive_type,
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
    let index = choice((positions.map(Step::Positions), name.map(Step::Label)));
    proj.define(
        primary
            .foldl_with(
                just(Token::Dot).ignore_then(index).repeated(),
                |t, step, e| match step {
                    Step::Positions(all) => all
                        .into_iter()
                        .fold(t, |t, i| Ast::Project(Box::new(t), i, span(e))),
                    Step::Label(label) => Ast::Get(Box::new(t), label, span(e)),
                },
            )
            .boxed(),
    );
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
                .ignore_then(unary.clone())
                .map(|a| Ast::Lift(Box::new(a))),
            just(Token::Lower)
                .ignore_then(unary)
                .map(|a| Ast::Lower(Box::new(a))),
            app,
        ))
    })
    .boxed();
    let binary = |name: (&'static str, Span), a, b| Ast::Operator(name.0, name.1, vec![a, b]);
    // `a * b` multiplies; a `*` nothing can follow as an operand is `T*`.
    let mul = unary
        .clone()
        .foldl(
            choice((
                operator(Token::Star, BINARY[2].0),
                operator(Token::Slash, BINARY[3].0),
            ))
            .then(unary.map(Some))
            .or(operator(Token::Star, REPETITION).map(|op| (op, None)))
            .repeated(),
            move |a, (op, b)| match b {
                Some(b) => binary(op, a, b),
                None => Ast::Operator(op.0, op.1, vec![a]),
            },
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
        add.map_with(|domain, e| (domain, span(e)))
            .then(just(Token::Arrow).ignore_then(arrow.clone()).or_not())
            .map_with(|((domain, at), body), e| match body {
                None => domain,
                Some(body) => Ast::Lambda {
                    parameter: "",
                    domain: Some(Box::new(Ast::Lift(Box::new(domain)))),
                    body: Box::new(body),
                    span: span(e),
                    arrow: true,
                    domain_span: Some(at),
                },
            })
            .boxed(),
    );
    let element = name
        .then_ignore(just(Token::Colon))
        .then(arrow.clone())
        .map_with(|(label, content), e| Ast::Field(label, Box::new(content), span(e), false))
        .or(arrow);
    let tuple = element
        .separated_by(just(Token::Comma))
        .at_least(1)
        .collect::<Vec<_>>()
        .map(|parts| one_or(parts, |parts| Ast::Tuple(parts, false)));
    let meet = tuple
        .separated_by(just(Token::Ampersand))
        .at_least(1)
        .collect::<Vec<_>>()
        .map(|parts| one_or(parts, Ast::Meet));
    sum.define(
        meet.separated_by(just(Token::Bar))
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
            Some(type_of) => {
                let s = span(e);
                let id = Ast::Lambda {
                    parameter: ASCRIBED,
                    domain: Some(Box::new(type_of)),
                    body: Box::new(Ast::Name(ASCRIBED, s.clone())),
                    span: s.clone(),
                    arrow: false,
                    domain_span: None,
                };
                Ast::Apply(Box::new(id), Box::new(t), s)
            }
        });
    term.define(
        statements
            .then(ascribed)
            .map(|(s, b)| definitions(s, b))
            .boxed(),
    );
    (term.boxed(), statement)
}

/// The labels of a record written out, `(a: x, b: y)`, or of a `given` of one, each with the
/// span of the label.
pub fn written_labels<'s>(term: &Ast<'s>) -> Option<Vec<(&'s str, Span)>> {
    let label = |part: &Ast<'s>| match part {
        Ast::Field(label, _, span, _) => Some((*label, span.start..span.start + label.len())),
        _ => None,
    };
    match term {
        Ast::Given(inside, _) => written_labels(inside),
        Ast::Field(..) => Some(vec![label(term)?]),
        Ast::Tuple(parts, _) => parts.iter().map(label).collect(),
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
/// `ast` as written between parentheses: a tuple or a label says so.
pub(super) fn parenthesized(ast: Ast<'_>) -> Ast<'_> {
    match ast {
        Ast::Tuple(parts, _) => Ast::Tuple(parts, true),
        Ast::Field(label, content, span, _) => Ast::Field(label, content, span, true),
        ast => ast,
    }
}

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
