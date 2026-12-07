//! The grammar of the surface syntax, chumsky over the tokens of `lex.rs`, into an `Ast` whose
//! names are not resolved yet. Loosest first:
//!
//! ```text
//! file            := inner_attribute* (attribute* item ";")*
//! inner_attribute := "#" "!" "[" name "]"
//! attribute       := "#" "[" name "]"
//! item            := def | given | module | use
//! def             := "private"? "def" name "::" sum "=" term
//! given           := "given" name "::" sum
//! module          := "private"? "native"? "mod" name
//! use             := "use" path | "use" proj "." "*"
//! path            := name ("." name)*
//! term            := (local ";")* ascribed
//! body            := (local ";")* sum
//! local           := let | "native"? "mod" name | use
//! let             := "let" name ("::" sum)? "=" term
//! ascribed        := sum ("::" sum)?
//! sum             := meet ("|" meet)*
//! meet            := tuple ("&" tuple)*
//! tuple           := element ("," element)*
//! element         := name ":" arrow | arrow
//! arrow           := many ("->" arrow)?
//! many            := unary "*"*
//! unary           := "lift" unary | "lower" unary | app
//! app             := head proj*
//! head            := "unbox" proj | "fold" proj proj | "Univ" proj | proj
//! proj            := primary ("." index)*
//! index           := nat | name
//! primary         := atom | base level? | name level? | "key" | "!" | "(" ")" | "(" term ")"
//!                  | "{" term? "}" | lambda | "μ" name "." body
//! atom            := number level? | text level? | "#" word level?
//! base            := "Num" | "Int" | "Text" | "Atom" | "Any"
//! level           := "@" int
//! lambda          := name "=>" body | "(" name "::" sum ")" "=>" body
//!                  | "(" name "::" sum ")" "->" arrow
//! ```
//!
//! After a dot `0.1` is two indices. A word after `#` may be a keyword: an atom is data and
//! never stands for a definition. The spelling and the binding are the SPEC's "How a term is
//! written". Knows tokens; nothing of programs or the core. Over 300 lines: one grammar and the
//! syntax tree it builds.

use std::{borrow::Cow, ops::Range};

use chumsky::{input::ValueInput, prelude::*, recovery::skip_until};

use super::lex::Token;

pub type Span = Range<usize>;

/// The level a name, a number or a text is written on.
pub type Level = i64;

pub type Extra<'t, 's> = extra::Err<Rich<'t, Token<'s>, SimpleSpan>>;

/// Whether a top-level declaration is an entry of the file's root record. Closed set.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Qualifier {
    #[default]
    Public,
    /// Usable in its file, no entry of its root record.
    Private,
}

/// What a statement is. Closed: the items of a file and the locals of a term.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StatementKind {
    /// `def name :: T = value`, at the top of a file.
    Def,
    /// `let name = value`, or `let name :: T = value`, in a term.
    Let,
    /// `given name :: T`: the rest of the file is a function of it.
    Given,
    /// `mod name`, or `native mod name`: the root of the file named so, or its native side.
    Mod,
    /// `use a.b`: binds `b` to `a.b`.
    Use,
    /// `use e.*`: binds every label of the record `e`.
    UseAll,
}

/// One statement: what it binds and where. `span` is the bound name's (of `use e.*`, `e`'s),
/// `value_span` the value's (of a `given`, its type's), `whole` the statement's to its
/// semicolon. The value of a `mod` is `Ast::Module`; of a `given`, nothing.
#[derive(Debug, Clone)]
pub struct Statement<'s> {
    pub kind: StatementKind,
    pub name: &'s str,
    pub span: Span,
    pub type_of: Option<Box<Ast<'s>>>,
    pub value: Ast<'s>,
    pub value_span: Span,
    pub whole: Span,
    pub qualifier: Qualifier,
}

/// `#![name]` of the file, or `#[name]` of the item after it.
#[derive(Debug, Clone)]
pub struct Attribute<'s> {
    pub name: &'s str,
    pub span: Span,
    pub inner: bool,
}

/// A file: its attributes, then its items in order.
#[derive(Debug, Clone)]
pub struct File<'s> {
    pub attributes: Vec<Attribute<'s>>,
    pub statements: Vec<Statement<'s>>,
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
    /// `name@n`, which no name has: only a base type has levels.
    Levelled(&'s str, Level, Span),
    /// `Num`, `Int`, `Text`, `Atom` or `Any`, with the level written after it.
    Base(&'s str, Option<Level>, Span),
    /// `#name`, or `#name@n` with a level; the name may be a keyword.
    Bare(&'s str, Level),
    /// `key`, the key of the scope it is written in.
    Key(Span),
    /// `unbox a`
    Unbox(Box<Ast<'s>>, Span),
    /// `fold f a`
    Fold(Box<Ast<'s>>, Box<Ast<'s>>, Span),
    /// `Univ n`, the type of the values on level `n`.
    Univ(Box<Ast<'s>>, Span),
    /// `e :: T`
    Ascribed(Box<Ast<'s>>, Box<Ast<'s>>, Span),
    /// `T*`, the span the star's.
    Many(Box<Ast<'s>>, Span),
    Boxed(Box<Ast<'s>>),
    Lift(Box<Ast<'s>>),
    Lower(Box<Ast<'s>>),
    /// `μ name. body`, the span of the whole.
    Mu(&'s str, Box<Ast<'s>>, Span),
    /// The root of the file named so, from `mod name;`; the span is the name's. Of
    /// `native mod name;` the module's native side, whatever file is served under the name.
    Module(&'s str, Span, bool),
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

/// The parsers of terms, of the statements a term starts with, and of a file's items, sharing
/// their recursion.
pub struct Parsers<'t, 's, I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>> {
    term: Boxed<'t, 't, I, Ast<'s>, Extra<'t, 's>>,
    item: Boxed<'t, 't, I, Statement<'s>, Extra<'t, 's>>,
}

/// A whole term, to the end of the input.
pub fn term_grammar<'t, 's: 't, I>() -> impl Parser<'t, I, Ast<'s>, Extra<'t, 's>>
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    parsers().term.then_ignore(end())
}

/// A whole file, to the end of the input. It recovers from an error in an item by skipping to
/// its semicolon, an error and no item; the items around it are parsed as usual (what an
/// editor needs of a file being edited).
pub fn file_grammar<'t, 's: 't, I>() -> impl Parser<'t, I, File<'s>, Extra<'t, 's>>
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    let Parsers { item, .. } = parsers();
    let skipped = any().and_is(just(Token::Semicolon).not()).ignored();
    let junk = skipped
        .clone()
        .repeated()
        .at_least(1)
        .then(just(Token::Semicolon))
        .validate(|_, e, emitter| {
            emitter.emit(Rich::custom(e.span(), "not a statement"));
            None
        });
    let statement = item.map(Some).recover_with(skip_until(
        skipped,
        just(Token::Semicolon).ignored(),
        || None,
    ));
    items(choice((statement, junk))).then_ignore(end())
}

/// A file, then a term at its end, to the end of the input: what a prompt is asked, the term
/// read where the file's definitions are in scope. An item that does not parse is an error;
/// none is skipped, since what follows the items is no item.
pub fn session_grammar<'t, 's: 't, I>() -> impl Parser<'t, I, (File<'s>, Ast<'s>), Extra<'t, 's>>
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    let Parsers { item, term, .. } = parsers();
    items(item.map(Some)).then(term).then_ignore(end())
}

/// The attributes of a file, then its items, each `statement` with the attributes before it;
/// a statement that is `None` was skipped.
fn items<'t, 's: 't, I>(
    statement: impl Parser<'t, I, Option<Statement<'s>>, Extra<'t, 's>> + Clone,
) -> impl Parser<'t, I, File<'s>, Extra<'t, 's>> + Clone
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    let name = select! { Token::Name(n) => n }.labelled("attribute");
    let attribute = move |inner: bool| {
        let opening = match inner {
            true => just(Token::Hash).then(just(Token::Bang)).ignored().boxed(),
            false => just(Token::Hash).ignored().boxed(),
        };
        opening
            .ignore_then(name.delimited_by(just(Token::OpenBracket), just(Token::CloseBracket)))
            .map_with(move |name, e| Attribute {
                name,
                span: span(e),
                inner,
            })
    };
    let outer = attribute(false).repeated().collect::<Vec<_>>();
    attribute(true)
        .repeated()
        .collect::<Vec<_>>()
        .then(outer.then(statement).repeated().collect::<Vec<_>>())
        .map(|(mut attributes, items)| {
            let mut statements = Vec::new();
            for (outer, statement) in items {
                attributes.extend(outer);
                statements.extend(statement);
            }
            File {
                attributes,
                statements,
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
    let named = name.map_with(|n, e| (n, span(e)));
    let typed = |keyword: Token<'s>| {
        just(keyword)
            .ignore_then(named)
            .then_ignore(just(Token::DoubleColon))
            .then(sum.clone().map_with(|t, e| (t, span(e))))
    };
    let valued = term.clone().map_with(|t, e| (t, span(e)));
    let qualifier = just(Token::Private)
        .to(Qualifier::Private)
        .or_not()
        .map(Option::unwrap_or_default);
    let local_let = just(Token::Let)
        .ignore_then(named)
        .then(just(Token::DoubleColon).ignore_then(sum.clone()).or_not())
        .then_ignore(just(Token::Assign))
        .then(valued.clone())
        .then_ignore(just(Token::Semicolon))
        .map_with(
            |(((name, at), type_of), (value, value_span)), e| Statement {
                kind: StatementKind::Let,
                name,
                span: at,
                type_of: type_of.map(Box::new),
                value,
                value_span,
                whole: span(e),
                qualifier: Qualifier::Public,
            },
        );
    let def = qualifier
        .clone()
        .then(typed(Token::Def))
        .then_ignore(just(Token::Assign))
        .then(valued)
        .then_ignore(just(Token::Semicolon))
        .map_with(
            |((qualifier, ((name, at), (type_of, _))), (value, value_span)), e| Statement {
                kind: StatementKind::Def,
                name,
                span: at,
                type_of: Some(Box::new(type_of)),
                value,
                value_span,
                whole: span(e),
                qualifier,
            },
        );
    let given = typed(Token::Given)
        .then_ignore(just(Token::Semicolon))
        .map_with(|((name, at), (type_of, type_span)), e| Statement {
            kind: StatementKind::Given,
            name,
            span: at,
            type_of: Some(Box::new(type_of)),
            value: Ast::Sum(Vec::new()),
            value_span: type_span,
            whole: span(e),
            qualifier: Qualifier::Public,
        });
    let module = |qualifier: Boxed<'t, 't, I, Qualifier, Extra<'t, 's>>| {
        qualifier
            .then(just(Token::Native).or_not())
            .then_ignore(just(Token::Mod))
            .then(named)
            .then_ignore(just(Token::Semicolon))
            .map_with(|((qualifier, native), (name, at)), e| Statement {
                kind: StatementKind::Mod,
                name,
                span: at.clone(),
                type_of: None,
                value: Ast::Module(name, at.clone(), native.is_some()),
                value_span: at,
                whole: span(e),
                qualifier,
            })
    };
    let used = just(Token::Use)
        .ignore_then(proj.clone().map_with(|p: Ast<'s>, e| (p, span(e))))
        .then(just(Token::Dot).then(just(Token::Star)).or_not())
        .then_ignore(just(Token::Semicolon))
        .map_with(|parts, e| (parts, span(e)))
        .validate(|(((value, value_span), all), whole), _, emitter| {
            let statement = |kind, name, at| Statement {
                kind,
                name,
                span: at,
                type_of: None,
                value: value.clone(),
                value_span: value_span.clone(),
                whole: whole.clone(),
                qualifier: Qualifier::Public,
            };
            match (all, last_name(&value)) {
                (Some(_), _) => statement(StatementKind::UseAll, "", value_span.clone()),
                (None, Some((name, at))) => statement(StatementKind::Use, name, at),
                (None, None) => {
                    emitter.emit(Rich::custom(
                        SimpleSpan::from(whole.clone()),
                        "use a path, or a record followed by .*",
                    ));
                    statement(StatementKind::UseAll, "", value_span.clone())
                }
            }
        });
    let local = choice((
        local_let,
        module(empty().to(Qualifier::Public).boxed()),
        used.clone(),
    ))
    .labelled("statement")
    .boxed();
    let item = choice((def, given, module(qualifier.boxed()), used))
        .labelled("statement")
        .boxed();
    let statements = local.clone().repeated().collect::<Vec<_>>();
    let body = statements
        .clone()
        .then(sum.clone())
        .map(|(s, b)| definitions(s, b));
    let binder = name
        .then_ignore(just(Token::DoubleColon))
        .then(sum.clone().map_with(|domain, e| (domain, span(e))))
        .delimited_by(just(Token::Open), just(Token::Close));

    // Every atom written out may be followed by `@n`, its level; `@-n` is below level 0.
    let level_number = select! { Token::Number(n) => n }
        .try_map(|n: &str, span| {
            n.parse::<Level>()
                .map_err(|_| Rich::custom(span, "whole number expected"))
        })
        .labelled("level");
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
    let word = select! {
        Token::Name(n) => n,
        Token::Base(n) => n,
        Token::Mu(n) => n,
        Token::Univ => "Univ",
        Token::Unbox => "unbox",
        Token::Fold => "fold",
        Token::Key => "key",
        Token::Lift => "lift",
        Token::Lower => "lower",
        Token::Given => "given",
        Token::Def => "def",
        Token::Let => "let",
        Token::Mod => "mod",
        Token::Use => "use",
        Token::Native => "native",
        Token::Private => "private",
    }
    .labelled("word");
    let bare = just(Token::Hash)
        .ignore_then(word)
        .then(level.clone())
        .map(|(name, level)| Ast::Bare(name, level));
    let base = select! { Token::Base(b) => b }
        .map_with(|b, e| (b, span(e)))
        .then(written_level.clone().or_not())
        .map(|((b, at), level)| Ast::Base(b, level, at));
    let key = just(Token::Key).map_with(|_, e| Ast::Key(span(e)));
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
    let recursive_type = select! { Token::Mu(_) => () }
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
            bare,
            base,
            key,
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
    let head = choice((
        just(Token::Unbox)
            .ignore_then(proj.clone())
            .map_with(|a, e| Ast::Unbox(Box::new(a), span(e))),
        just(Token::Fold)
            .ignore_then(proj.clone())
            .then(proj.clone())
            .map_with(|(f, a), e| Ast::Fold(Box::new(f), Box::new(a), span(e))),
        just(Token::Univ)
            .ignore_then(proj.clone())
            .map_with(|n, e| Ast::Univ(Box::new(n), span(e))),
        proj.clone(),
    ));
    let app = head
        .foldl_with(proj.repeated(), |f, a, e| {
            Ast::Apply(Box::new(f), Box::new(a), span(e))
        })
        .boxed();
    let unary = recursive(|unary| {
        choice((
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
    let many = unary
        .foldl(
            just(Token::Star).map_with(|_, e| span(e)).repeated(),
            |a, star| Ast::Many(Box::new(a), star),
        )
        .boxed();
    arrow.define(
        many.map_with(|domain, e| (domain, span(e)))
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
            Some(type_of) => Ast::Ascribed(Box::new(t), Box::new(type_of), span(e)),
        });
    term.define(
        statements
            .then(ascribed)
            .map(|(s, b)| definitions(s, b))
            .boxed(),
    );
    Parsers {
        term: term.boxed(),
        item,
    }
}

/// The name a path ends in, `b` of `a.b`, and where it is written; `None` for what is no path.
fn last_name<'s>(path: &Ast<'s>) -> Option<(&'s str, Span)> {
    fn is_path(ast: &Ast) -> bool {
        match ast {
            Ast::Name(..) => true,
            Ast::Get(inside, _, _) => is_path(inside),
            _ => false,
        }
    }
    match path {
        Ast::Name(name, span) => Some((*name, span.clone())),
        Ast::Get(inside, label, span) if is_path(inside) => {
            Some((*label, span.end - label.len()..span.end))
        }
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
