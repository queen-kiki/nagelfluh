//! The grammar of the surface syntax, chumsky over the tokens of `lex.rs`, into an `Ast` whose
//! names are not resolved yet. Loosest first:
//!
//! ```text
//! file            := inner_attribute* (attribute* item ";")*
//! inner_attribute := "#" "!" "[" name "]"
//! attribute       := "#" "[" name "]"
//! item            := qualifier* (def | given | module | use)
//! qualifier       := "private" | "native"
//! def             := "def" name "::" sum ("=" term)?
//! given           := "given" name "::" sum
//! module          := "mod" name
//! use             := "use" path | "use" proj "." "*"
//! path            := name ("." name)*
//! term            := (local ";")* ascribed
//! body            := (local ";")* sum
//! local           := qualifier* (let | module | use)
//! let             := "let" name ("::" sum)? "=" term
//! ascribed        := sum ("::" sum)?
//! sum             := meet ("|" meet)*
//! meet            := tuple ("&" tuple)*
//! tuple           := element ("," element)*
//! element         := word ":" arrow | arrow
//! arrow           := app ("->" reach)?
//! reach           := (local ";")* element
//! app             := head proj*
//! head            := ("unbox" | "lift" | "lower") head | "fold" proj proj | proj
//! proj            := primary ("." index | "*")*
//! index           := nat | word
//! primary         := atom | base level? | name level? | "key" | "!" | "(" ")"
//!                  | "(" term ","? ")" ("=>" reach)? | "{" (term ","?)? "}" | name "=>" reach
//!                  | "μ" name "." body
//! atom            := "#" (word | number) level?
//! base            := "Atom" | "Univ"
//! level           := "@" int
//! ```
//!
//! A parameter is written `(x :: D)`: before `=>`, or as the domain of `->`, parentheses
//! holding `name :: sum` bind the name. They are read once, as a term, and made a parameter
//! after; trying a parameter and then a term would read nested parameters exponentially often.
//! Which qualifiers a statement may have, and which statements a file or a term may have, is
//! checked after reading it, so that a misplaced one is named.
//!
//! A `def` has no value written exactly when it is `native`: its value is the native side's.
//! After a dot `0.1` is two indices; after `#` a number is a name, `#1.5` one. A word after `#`, before `:` and after `.` may be a
//! keyword: an atom and a label are data and never stand for a definition. A function and the
//! codomain of `->` reach over `l:` and `->`, not over `,`, `&` or `|`: so a sum of functions
//! and a record of them are written without brackets, and the type of a function and the
//! function read alike. The spelling and the binding are the SPEC's "How a term is
//! written". Knows tokens; nothing of programs or the core. Over 300 lines: one grammar and the
//! syntax tree it builds.

use std::ops::Range;

use chumsky::{input::ValueInput, prelude::*, recovery::skip_until};

use super::lex::Token;

pub type Span = Range<usize>;

/// The level a name is written on.
pub type Level = i64;

/// How loosely each construct binds, loosest first: the rules of the table above from `term`
/// down to `primary`. The formatter writes brackets by them.
pub(super) mod tightness {
    /// `e :: T` and statements.
    pub const TOP: u8 = 0;
    pub const SUM: u8 = 1;
    pub const MEET: u8 = 2;
    pub const TUPLE: u8 = 3;
    /// `l: e`
    pub const ELEMENT: u8 = 4;
    /// `A -> B`, and what reaches as far: a function, a `μ`.
    pub const ARROW: u8 = 5;
    /// An application and the formers written in front of their operands.
    pub const APP: u8 = 6;
    /// `.l`, `.i` and `*`.
    pub const PROJ: u8 = 7;
    pub const PRIMARY: u8 = 8;
}

pub type Extra<'t, 's> = extra::Err<Rich<'t, Token<'s>, SimpleSpan>>;

/// Whether a top-level declaration is an entry of the file's root record. Closed set.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Qualifier {
    #[default]
    Public,
    /// Usable in its file, no entry of its root record.
    Private,
}

/// What kind of statement one is, without what it binds: what an outline and a prompt tell.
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

/// One statement: what it binds, how it is qualified, and where it is written, to its
/// semicolon.
#[derive(Debug, Clone)]
pub struct Statement {
    pub binding: Binding,
    pub qualifier: Qualifier,
    pub whole: Span,
}

/// What a statement binds, and to what. Closed: the items of a file and the locals of a term.
#[derive(Debug, Clone)]
pub enum Binding {
    /// `def name :: T = value`, at the top of a file; `native def name :: T`, whose value is
    /// the native side's, has none.
    Def {
        name: Named,
        type_of: Spanned,
        value: Option<Spanned>,
    },
    /// `let name = value`, or `let name :: T = value`, in a term.
    Let {
        name: Named,
        type_of: Option<Spanned>,
        value: Spanned,
    },
    /// `given name :: T`: the rest of the file is a function of it.
    Given { name: Named, type_of: Spanned },
    /// `mod name`, or `native mod name`: the root of the file named so, or its native side,
    /// whatever file is served under the name.
    Mod { name: Named, native: bool },
    /// `use a.b`: binds `b` to `a.b`.
    Use { name: Named, path: Spanned },
    /// `use e.*`: binds every label of the record `e`.
    UseAll { record: Spanned },
}

/// A name and where it is written.
#[derive(Debug, Clone)]
pub struct Named {
    pub name: String,
    pub span: Span,
}

/// A term and where it is written, from its first token, a bracket too.
#[derive(Debug, Clone)]
pub struct Spanned {
    pub ast: Ast,
    pub span: Span,
}

impl Statement {
    pub fn kind(&self) -> StatementKind {
        match self.binding {
            Binding::Def { .. } => StatementKind::Def,
            Binding::Let { .. } => StatementKind::Let,
            Binding::Given { .. } => StatementKind::Given,
            Binding::Mod { .. } => StatementKind::Mod,
            Binding::Use { .. } => StatementKind::Use,
            Binding::UseAll { .. } => StatementKind::UseAll,
        }
    }

    /// The name the statement binds; `use e.*` binds the labels of `e`, which it does not name.
    pub fn name(&self) -> Option<&Named> {
        match &self.binding {
            Binding::Def { name, .. }
            | Binding::Let { name, .. }
            | Binding::Given { name, .. }
            | Binding::Mod { name, .. }
            | Binding::Use { name, .. } => Some(name),
            Binding::UseAll { .. } => None,
        }
    }

    /// The type written for the name.
    pub fn type_of(&self) -> Option<&Spanned> {
        match &self.binding {
            Binding::Def { type_of, .. } | Binding::Given { type_of, .. } => Some(type_of),
            Binding::Let { type_of, .. } => type_of.as_ref(),
            _ => None,
        }
    }

    /// The term the statement binds its name, or the labels of `use e.*`, to as written: a
    /// value, a path or a record. A `mod` and a `given` have none.
    pub fn value(&self) -> Option<&Spanned> {
        match &self.binding {
            Binding::Def { value, .. } => value.as_ref(),
            Binding::Let { value, .. } => Some(value),
            Binding::Use { path, .. } => Some(path),
            Binding::UseAll { record } => Some(record),
            Binding::Given { .. } | Binding::Mod { .. } => None,
        }
    }
}

/// `#![name]` of the file, or `#[name]` of the item after it.
#[derive(Debug, Clone)]
pub struct Attribute {
    pub name: String,
    pub span: Span,
    pub inner: bool,
}

/// A file: its attributes, then its items in order.
#[derive(Debug, Clone)]
pub struct File {
    pub attributes: Vec<Attribute>,
    pub statements: Vec<Statement>,
}

/// A parsed term, names unresolved, as it is written. Every node has the span it is written at,
/// of the whole construct unless said otherwise; one made where nothing is written has an
/// empty span.
#[derive(Debug, Clone)]
pub enum Ast {
    Name(String, Span),
    /// `name@n`, which no name has: only a base type has levels.
    Levelled(String, Level, Span),
    /// `Atom` or `Univ`, with the level written after it.
    Base(String, Option<Level>, Span),
    /// `#name`, or `#name@n` with a level; the name may be a keyword.
    Bare(String, Level, Span),
    /// `key`, the key of the scope it is written in.
    Key(Span),
    /// `unbox a`
    Unbox(Box<Ast>, Span),
    /// `fold f a`
    Fold(Box<Ast>, Box<Ast>, Span),
    /// `e :: T`, the span of the whole, then of `T`.
    Ascribed(Box<Ast>, Box<Ast>, Span, Span),
    /// `T*`, the span the star's.
    Many(Box<Ast>, Span),
    /// `{a}`
    Boxed(Box<Ast>, Span),
    /// `lift a`
    Lift(Box<Ast>, Span),
    /// `lower a`
    Lower(Box<Ast>, Span),
    /// `μ name. body`
    Mu(String, Box<Ast>, Span),
    /// `x => body` or `(x :: D) => body`: `domain_span` where `D` is written, `body_span` where
    /// the body is, from its first token, a bracket too.
    Lambda {
        parameter: String,
        domain: Option<Box<Ast>>,
        body: Box<Ast>,
        span: Span,
        domain_span: Option<Span>,
        body_span: Span,
    },
    /// `A -> B`, or `(x :: A) -> B` with its parameter; the domain as written, where it is
    /// written at `domain_span`.
    Arrow {
        parameter: Option<String>,
        domain: Box<Ast>,
        codomain: Box<Ast>,
        span: Span,
        domain_span: Span,
    },
    Apply(Box<Ast>, Box<Ast>, Span),
    Project(Box<Ast>, usize, Span),
    /// `t.l`
    Get(Box<Ast>, String, Span),
    /// `l: e`: where the content is written, from its first token, a bracket too; and whether
    /// the field is written in brackets of its own.
    Field {
        label: String,
        content: Box<Ast>,
        span: Span,
        content_span: Span,
        bracketed: bool,
    },
    /// The parts, and whether they are written in brackets.
    Tuple(Vec<Ast>, bool, Span),
    /// `a | b`, and `!`, the sum of no parts.
    Sum(Vec<Ast>, Span),
    /// `a & b`
    Meet(Vec<Ast>, Span),
    Define(Box<Statement>, Box<Ast>),
}

impl Ast {
    /// The terms written in this one, each once.
    pub fn children(&self) -> Vec<&Ast> {
        match self {
            Ast::Name(..) | Ast::Levelled(..) | Ast::Base(..) | Ast::Bare(..) | Ast::Key(..) => {
                Vec::new()
            }
            Ast::Unbox(a, _) | Ast::Many(a, _) => vec![a],
            Ast::Fold(a, b, _) | Ast::Ascribed(a, b, ..) => vec![a, b],
            Ast::Boxed(a, _)
            | Ast::Lift(a, _)
            | Ast::Lower(a, _)
            | Ast::Mu(_, a, _)
            | Ast::Project(a, _, _)
            | Ast::Get(a, _, _)
            | Ast::Field { content: a, .. } => vec![a],
            Ast::Lambda { domain, body, .. } => {
                domain.iter().map(|d| &**d).chain([&**body]).collect()
            }
            Ast::Arrow {
                domain, codomain, ..
            } => vec![domain, codomain],
            Ast::Apply(a, b, _) => vec![a, b],
            Ast::Tuple(parts, ..) | Ast::Sum(parts, _) | Ast::Meet(parts, _) => {
                parts.iter().collect()
            }
            Ast::Define(statement, body) => {
                let written = statement.type_of().into_iter().chain(statement.value());
                written.map(|part| &part.ast).chain([&**body]).collect()
            }
        }
    }

    /// Where the node is written.
    pub fn span(&self) -> Span {
        match self {
            Ast::Name(_, span)
            | Ast::Levelled(_, _, span)
            | Ast::Base(_, _, span)
            | Ast::Bare(_, _, span)
            | Ast::Key(span)
            | Ast::Unbox(_, span)
            | Ast::Fold(_, _, span)
            | Ast::Ascribed(_, _, span, _)
            | Ast::Boxed(_, span)
            | Ast::Lift(_, span)
            | Ast::Lower(_, span)
            | Ast::Mu(_, _, span)
            | Ast::Lambda { span, .. }
            | Ast::Arrow { span, .. }
            | Ast::Apply(_, _, span)
            | Ast::Project(_, _, span)
            | Ast::Get(_, _, span)
            | Ast::Field { span, .. }
            | Ast::Tuple(_, _, span)
            | Ast::Sum(_, span)
            | Ast::Meet(_, span) => span.clone(),
            Ast::Many(of, star) => of.span().start..star.end,
            Ast::Define(statement, body) => statement.whole.start..body.span().end,
        }
    }
}

/// What follows a term written whole: a dot and what follows it, or `*`.
#[derive(Clone)]
enum Step {
    Positions(Vec<usize>),
    Label(String),
    Many,
}

/// The parsers of terms, of the statements a term starts with, and of a file's items, sharing
/// their recursion.
pub struct Parsers<'t, 's, I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>> {
    term: Boxed<'t, 't, I, Ast, Extra<'t, 's>>,
    /// A statement of a file.
    item: Boxed<'t, 't, I, Statement, Extra<'t, 's>>,
    /// A statement written in a file: an item, or a `let`, which is named as misplaced.
    in_file: Boxed<'t, 't, I, Statement, Extra<'t, 's>>,
}

/// A whole term, to the end of the input.
pub fn term_grammar<'t, 's: 't, I>() -> impl Parser<'t, I, Ast, Extra<'t, 's>>
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    parsers().term.then_ignore(end())
}

/// A whole file, to the end of the input. It recovers from an error in an item by skipping to
/// the semicolon before the next item, an error and no item; the items around it are parsed as
/// usual (what an editor needs of a file being edited). An item is known to start at `def`,
/// `given` and a qualifier; `mod` and `use` start statements of terms too.
pub fn file_grammar<'t, 's: 't, I>() -> impl Parser<'t, I, File, Extra<'t, 's>>
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    let Parsers { in_file, .. } = parsers();
    let next_item = choice((
        just(Token::Def),
        just(Token::Given),
        just(Token::Private),
        just(Token::Native),
    ))
    .ignored()
    .or(end());
    let item_ends = just(Token::Semicolon).then(next_item.rewind()).ignored();
    let junk = any()
        .and_is(item_ends.clone().not())
        .repeated()
        .at_least(1)
        .then(item_ends.clone())
        .validate(|_, e, emitter| {
            emitter.emit(Rich::custom(e.span(), "not a statement"));
            None
        });
    let statement = in_file
        .map(Some)
        .recover_with(skip_until(any().ignored(), item_ends, || None));
    items(choice((statement, junk))).then_ignore(end())
}

/// A file, then a term at its end, to the end of the input: what a prompt is asked, the term
/// read where the file's definitions are in scope. An item that does not parse is an error;
/// none is skipped, since what follows the items is no item.
pub fn session_grammar<'t, 's: 't, I>() -> impl Parser<'t, I, (File, Ast), Extra<'t, 's>>
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    let Parsers { item, term, .. } = parsers();
    items(item.map(Some)).then(term).then_ignore(end())
}

/// The attributes of a file, then its items, each `statement` with the attributes before it;
/// a statement that is `None` was skipped.
fn items<'t, 's: 't, I>(
    statement: impl Parser<'t, I, Option<Statement>, Extra<'t, 's>> + Clone,
) -> impl Parser<'t, I, File, Extra<'t, 's>> + Clone
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    let name = select! { Token::Name(n) => n.to_owned() }.labelled("attribute");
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
    let mut element = Recursive::declare();

    let name = select! { Token::Name(n) => n.to_owned() }.labelled("name");
    let Statements {
        item,
        in_file,
        local,
    } = statements(term.clone(), sum.clone(), proj.clone());
    let statements = local.repeated().collect::<Vec<_>>();
    let body = statements
        .clone()
        .then(sum.clone())
        .map(|(s, b)| definitions(s, b));
    let reach = statements
        .clone()
        .then(element.clone())
        .map(|(s, b)| definitions(s, b));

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
    let word = select! {
        Token::Name(n) => n.to_owned(),
        token if token.keyword().is_some() => token.keyword().expect("the guard has it").to_owned(),
    }
    .labelled("word");
    let spelled = select! { Token::Number(n) => n.to_owned() }.labelled("number");
    let bare = just(Token::Hash)
        .ignore_then(word.or(spelled))
        .then(level.clone())
        .map_with(|(name, level), e| Ast::Bare(name, level, span(e)));
    let base = select! { Token::Base(b) => b.to_owned() }
        .labelled("type")
        .map_with(|b, e| (b, span(e)))
        .then(written_level.clone().or_not())
        .map(|((b, at), level)| Ast::Base(b, level, at));
    let key = just(Token::Key).map_with(|_, e| Ast::Key(span(e)));
    let reach = reach.map_with(|body, e| (body, span(e)));
    let lambda = name
        .then_ignore(just(Token::FatArrow))
        .then(reach.clone())
        .map_with(|(parameter, (body, body_span)), e| Ast::Lambda {
            parameter,
            domain: None,
            body: Box::new(body),
            span: span(e),
            domain_span: None,
            body_span,
        });
    let recursive_type = select! { Token::Mu(_) => () }
        .labelled("μ")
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
        .map_with(|_, e| Ast::Tuple(Vec::new(), true, span(e)));
    let trailing_comma = just(Token::Comma).or_not();
    let paren = term
        .clone()
        .then_ignore(trailing_comma.clone())
        .delimited_by(just(Token::Open), just(Token::Close))
        .map_with(|inside, e| (inside, span(e)))
        .then(just(Token::FatArrow).ignore_then(reach.clone()).or_not())
        .validate(|((inside, at), body), e, emitter| {
            let Some((body, body_span)) = body else {
                return parenthesized(inside, at);
            };
            let (parameter, domain, domain_span) = match parameter(inside) {
                Ok((parameter, domain, at)) => (parameter, Some(Box::new(domain)), Some(at)),
                // Read on as `x => body` when it holds a name, so the body's uses of it resolve.
                Err(inside) => {
                    emitter.emit(Rich::custom(SimpleSpan::from(at), PARAMETER));
                    let name = match inside {
                        Ast::Name(name, _) => name,
                        _ => String::new(),
                    };
                    (name, None, None)
                }
            };
            Ast::Lambda {
                parameter,
                domain,
                body: Box::new(body),
                span: span(e),
                domain_span,
                body_span,
            }
        });
    let boxed = term
        .clone()
        .then_ignore(trailing_comma)
        .or_not()
        .delimited_by(just(Token::OpenBrace), just(Token::CloseBrace))
        .map_with(|inside, e| {
            let at = span(e);
            let inside = inside.unwrap_or_else(|| Ast::Tuple(Vec::new(), false, at.clone()));
            Ast::Boxed(Box::new(inside), at)
        });
    primary.define(
        choice((
            bare,
            base,
            key,
            just(Token::Bang).map_with(|_, e| Ast::Sum(Vec::new(), span(e))),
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
    let index = choice((positions.map(Step::Positions), word.map(Step::Label)));
    let postfix = choice((
        just(Token::Dot).ignore_then(index),
        just(Token::Star).to(Step::Many),
    ));
    proj.define(
        primary
            .foldl_with(postfix.repeated(), |t, step, e| match step {
                Step::Positions(all) => all
                    .into_iter()
                    .fold(t, |t, i| Ast::Project(Box::new(t), i, span(e))),
                Step::Label(label) => Ast::Get(Box::new(t), label, span(e)),
                Step::Many => Ast::Many(Box::new(t), span(e)),
            })
            .boxed(),
    );
    let head = recursive(|head| {
        choice((
            just(Token::Unbox)
                .ignore_then(head.clone())
                .map_with(|a, e| Ast::Unbox(Box::new(a), span(e))),
            just(Token::Lift)
                .ignore_then(head.clone())
                .map_with(|a, e| Ast::Lift(Box::new(a), span(e))),
            just(Token::Lower)
                .ignore_then(head)
                .map_with(|a, e| Ast::Lower(Box::new(a), span(e))),
            just(Token::Fold)
                .ignore_then(proj.clone())
                .then(proj.clone())
                .map_with(|(f, a), e| Ast::Fold(Box::new(f), Box::new(a), span(e))),
            proj.clone(),
        ))
    });
    let app = head
        .foldl_with(proj.repeated(), |f, a, e| {
            Ast::Apply(Box::new(f), Box::new(a), span(e))
        })
        .boxed();
    arrow.define(
        app.map_with(|domain, e| (domain, span(e)))
            .then(just(Token::Arrow).ignore_then(reach).or_not())
            .map_with(|((domain, at), codomain), e| {
                let Some((codomain, _)) = codomain else {
                    return domain;
                };
                let (parameter, domain, domain_span) = match parameter(domain) {
                    Ok((parameter, domain, at)) => (Some(parameter), domain, at),
                    Err(domain) => (None, domain, at),
                };
                Ast::Arrow {
                    parameter,
                    domain: Box::new(domain),
                    codomain: Box::new(codomain),
                    span: span(e),
                    domain_span,
                }
            })
            .boxed(),
    );
    element.define(
        word.then_ignore(just(Token::Colon))
            .then(arrow.clone().map_with(|content, e| (content, span(e))))
            .map_with(|(label, (content, content_span)), e| Ast::Field {
                label,
                content: Box::new(content),
                span: span(e),
                content_span,
                bracketed: false,
            })
            .or(arrow)
            .boxed(),
    );
    let tuple = element
        .separated_by(just(Token::Comma))
        .at_least(1)
        .collect::<Vec<_>>()
        .map_with(|parts, e| one_or(parts, |parts| Ast::Tuple(parts, false, span(e))));
    let meet = tuple
        .separated_by(just(Token::Ampersand))
        .at_least(1)
        .collect::<Vec<_>>()
        .map_with(|parts, e| one_or(parts, |parts| Ast::Meet(parts, span(e))));
    sum.define(
        meet.separated_by(just(Token::Bar))
            .at_least(1)
            .collect::<Vec<_>>()
            .map_with(|parts, e| one_or(parts, |parts| Ast::Sum(parts, span(e))))
            .boxed(),
    );
    let type_of = sum.clone().labelled("type").map_with(|t, e| (t, span(e)));
    let ascribed = sum
        .clone()
        .then(just(Token::DoubleColon).ignore_then(type_of).or_not())
        .map_with(|(t, type_of), e| match type_of {
            None => t,
            Some((type_of, at)) => Ast::Ascribed(Box::new(t), Box::new(type_of), span(e), at),
        });
    term.define(
        statements
            .then(ascribed)
            .map(|(s, b)| definitions(s, b))
            .labelled("term")
            .boxed(),
    );
    Parsers {
        term: term.boxed(),
        item,
        in_file,
    }
}

/// The statements, each read with any qualifiers and checked by `qualified`.
struct Statements<'t, 's, I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>> {
    item: Boxed<'t, 't, I, Statement, Extra<'t, 's>>,
    in_file: Boxed<'t, 't, I, Statement, Extra<'t, 's>>,
    /// A statement of a term.
    local: Boxed<'t, 't, I, Statement, Extra<'t, 's>>,
}

/// The statements of files and terms, over the parsers of a term, a type and a path.
fn statements<'t, 's: 't, I>(
    term: impl Parser<'t, I, Ast, Extra<'t, 's>> + Clone + 't,
    sum: impl Parser<'t, I, Ast, Extra<'t, 's>> + Clone + 't,
    proj: impl Parser<'t, I, Ast, Extra<'t, 's>> + Clone + 't,
) -> Statements<'t, 's, I>
where
    I: ValueInput<'t, Token = Token<'s>, Span = SimpleSpan>,
{
    let named = select! { Token::Name(n) => n.to_owned() }
        .labelled("name")
        .map_with(|name, e| Named {
            name,
            span: span(e),
        });
    let type_of = sum
        .labelled("type")
        .map_with(|ast, e| Spanned { ast, span: span(e) });
    let typed = |keyword: Token<'s>| {
        just(keyword)
            .ignore_then(named)
            .then_ignore(just(Token::DoubleColon))
            .then(type_of.clone())
    };
    let valued = term.map_with(|ast, e| Spanned { ast, span: span(e) });
    let def = typed(Token::Def)
        .then(just(Token::Assign).ignore_then(valued.clone()).or_not())
        .then_ignore(just(Token::Semicolon))
        .map_with(|((name, type_of), value), e| {
            let binding = Binding::Def {
                name,
                type_of,
                value,
            };
            statement(binding, span(e))
        })
        .boxed();
    let local_let = just(Token::Let)
        .ignore_then(named)
        .then(
            just(Token::DoubleColon)
                .ignore_then(type_of.clone())
                .or_not(),
        )
        .then_ignore(just(Token::Assign))
        .then(valued)
        .then_ignore(just(Token::Semicolon))
        .map_with(|((name, type_of), value), e| {
            let binding = Binding::Let {
                name,
                type_of,
                value,
            };
            statement(binding, span(e))
        })
        .boxed();
    let given = typed(Token::Given)
        .then_ignore(just(Token::Semicolon))
        .map_with(|(name, type_of), e| statement(Binding::Given { name, type_of }, span(e)))
        .boxed();
    let module = just(Token::Mod)
        .ignore_then(named)
        .then_ignore(just(Token::Semicolon))
        .map_with(|name, e| {
            let native = false;
            statement(Binding::Mod { name, native }, span(e))
        })
        .boxed();
    let used = just(Token::Use)
        .ignore_then(proj.map_with(|ast, e| Spanned { ast, span: span(e) }))
        .then(just(Token::Dot).then(just(Token::Star)).or_not())
        .then_ignore(just(Token::Semicolon))
        .validate(|(path, all), e, emitter| {
            let binding = match (all, last_name(&path.ast)) {
                (Some(_), _) => Binding::UseAll { record: path },
                (None, Some(name)) => Binding::Use { name, path },
                (None, None) => {
                    emitter.emit(Rich::custom(
                        e.span(),
                        "use a path, or a record followed by .*",
                    ));
                    Binding::UseAll { record: path }
                }
            };
            statement(binding, span(e))
        })
        .boxed();
    let qualifiers = choice((just(Token::Private), just(Token::Native)))
        .map_with(|qualifier, e| (qualifier, span(e)))
        .repeated()
        .collect::<Vec<_>>();
    let checked = move |statement, place| {
        qualifiers
            .clone()
            .then(statement)
            .validate(move |(qualifiers, statement), _, emitter| {
                let (statement, wrong) = qualified(qualifiers, statement, place);
                for (at, message) in wrong {
                    emitter.emit(Rich::custom(SimpleSpan::from(at), message));
                }
                statement
            })
            .labelled("statement")
            .boxed()
    };
    let item = || choice((def.clone(), given.clone(), module.clone(), used.clone()));
    Statements {
        item: checked(item().boxed(), Place::File),
        in_file: checked(item().or(local_let.clone()).boxed(), Place::File),
        local: checked(
            choice((local_let, module, used, def, given)).boxed(),
            Place::Term,
        ),
    }
}

/// A statement binding `binding`, written at `whole`, not qualified yet.
fn statement(binding: Binding, whole: Span) -> Statement {
    Statement {
        binding,
        qualifier: Qualifier::Public,
        whole,
    }
}

/// Where a statement is written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Place {
    File,
    Term,
}

/// `statement` with its `qualifiers` applied, and where it is wrong: written in the wrong
/// place, or qualified as it cannot be.
fn qualified<'s>(
    qualifiers: Vec<(Token<'s>, Span)>,
    mut statement: Statement,
    place: Place,
) -> (Statement, Vec<(Span, String)>) {
    let keyword = statement.kind().keyword();
    let at_keyword = statement.whole.start..statement.whole.start + keyword.len();
    let misplaced = match (place, statement.kind()) {
        (Place::File, StatementKind::Let) => Some("let is only in a term".to_owned()),
        (Place::Term, StatementKind::Def | StatementKind::Given) => {
            Some(format!("{keyword} is only at the top of a file"))
        }
        _ => None,
    };
    if let Some(misplaced) = misplaced {
        return (statement, vec![(at_keyword, misplaced)]);
    }
    let mut wrong = Vec::new();
    let mut seen: Vec<Token> = Vec::new();
    for (qualifier, at) in qualifiers {
        if seen.contains(&qualifier) {
            wrong.push((at, format!("{qualifier} twice")));
            continue;
        }
        seen.push(qualifier.clone());
        match (&qualifier, place, statement.kind()) {
            (Token::Private, Place::Term, _) => {
                wrong.push((at, "private is only at the top of a file".to_owned()));
            }
            (Token::Private, Place::File, StatementKind::Def | StatementKind::Mod) => {
                statement.qualifier = Qualifier::Private;
            }
            (Token::Native, _, StatementKind::Mod) => {
                if let Binding::Mod { native, .. } = &mut statement.binding {
                    *native = true;
                }
            }
            (Token::Native, _, StatementKind::Def) if statement.value().is_some() => {
                wrong.push((at, "a native def has no value".to_owned()));
            }
            (Token::Native, _, StatementKind::Def) => {}
            _ => wrong.push((at, format!("{keyword} cannot be {qualifier}"))),
        }
    }
    let native = seen.contains(&Token::Native);
    if let Binding::Def {
        value: value @ None,
        ..
    } = &mut statement.binding
        && !native
    {
        // Read on as `!`, so that only this is said of it.
        let at = statement.whole.end..statement.whole.end;
        *value = Some(Spanned {
            ast: Ast::Sum(Vec::new(), at.clone()),
            span: at,
        });
        wrong.push((at_keyword, "only a native def has no value".to_owned()));
    }
    (statement, wrong)
}

impl StatementKind {
    /// The keyword a statement of this kind starts with.
    pub fn keyword(self) -> &'static str {
        let token = match self {
            StatementKind::Def => Token::Def,
            StatementKind::Let => Token::Let,
            StatementKind::Given => Token::Given,
            StatementKind::Mod => Token::Mod,
            StatementKind::Use | StatementKind::UseAll => Token::Use,
        };
        token.keyword().expect("a statement starts with a keyword")
    }
}

/// What the parentheses before `=>`, or a domain before `->`, are not when they are no
/// parameter.
const PARAMETER: &str = "a parameter is written (x :: T)";

/// The parameter `(x :: D)` written as `ast`: its name, its domain and where the domain is
/// written; `ast` itself when it is no parameter. An ascription is written in parentheses
/// wherever an operand is, so one here was.
fn parameter(ast: Ast) -> Result<(String, Ast, Span), Ast> {
    match ast {
        Ast::Ascribed(value, domain, whole, at) => match *value {
            Ast::Name(name, _) => Ok((name, *domain, at)),
            value => Err(Ast::Ascribed(Box::new(value), domain, whole, at)),
        },
        ast => Err(ast),
    }
}

/// The name a path ends in, `b` of `a.b`, and where it is written; `None` for what is no path.
fn last_name(path: &Ast) -> Option<Named> {
    fn is_path(ast: &Ast) -> bool {
        match ast {
            Ast::Name(..) => true,
            Ast::Get(inside, _, _) => is_path(inside),
            _ => false,
        }
    }
    match path {
        Ast::Name(name, span) => Some(Named {
            name: name.clone(),
            span: span.clone(),
        }),
        Ast::Get(inside, label, span) if is_path(inside) => Some(Named {
            name: label.clone(),
            span: span.end - label.len()..span.end,
        }),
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

/// `ast` as written between parentheses: a tuple or a label says so.
fn parenthesized(ast: Ast, at: Span) -> Ast {
    match ast {
        Ast::Tuple(parts, _, _) => Ast::Tuple(parts, true, at),
        Ast::Field {
            label,
            content,
            content_span,
            ..
        } => Ast::Field {
            label,
            content,
            span: at,
            content_span,
            bracketed: true,
        },
        ast => ast,
    }
}

/// The one part itself, or several joined by `join`.
fn one_or(mut parts: Vec<Ast>, join: impl FnOnce(Vec<Ast>) -> Ast) -> Ast {
    match parts.len() {
        1 => parts.remove(0),
        _ => join(parts),
    }
}

/// `statements` in front of `body`, the first outermost.
pub fn definitions(statements: Vec<Statement>, body: Ast) -> Ast {
    statements
        .into_iter()
        .rev()
        .fold(body, |body, s| Ast::Define(Box::new(s), Box::new(body)))
}
