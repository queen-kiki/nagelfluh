//! Surface syntax for the kernel's `Term`.
//!
//! ```text
//! term    := (name (":" term)? "=" term ";")* tuple   definitions, each seen by the next
//! tuple   := element ("," element)*  tuple if there is at least one comma
//! element := label ":" arrow | arrow a labelled box, or an atom
//! arrow   := sum ("->" arrow)?       function type, right associative
//! sum     := product (("+" | "-") product)*
//! product := unary (("*" | "/") unary)*
//! unary   := "-" unary | app
//! app     := proj proj*              application, left associative
//! proj    := primary ("." index)*    projection, left associative, binds tighter than application
//! index   := nat | label | "(" term ")"  a position, a label, or a computed position
//! primary := "knob" number overrides?   a knob: `knob 0.3 (min: 0.0, max: 1.0, step: 0.01)`
//!          | float                   1.5
//!          | nat                     42
//!          | string                  "any text without a double quote"
//!          | name "=>" term          λ, the body reaches as far right as it can; "↦" works too
//!          | "(" name ":" term ")" "=>" term    λ with its parameter's type
//!          | "(" name ":" term ")" "->" term    dependent function type
//!          | name                    bound by an enclosing λ or definition, or in the environment
//!          | "{" term "}"            a box: one atom a tuple does not flatten into
//!          | "(" ")"                 the empty tuple
//!          | "(" term ")"
//! ```
//!
//! So `f x.0, y` reads as `((f (x.0)), y)` and `x => x, 1` as `x => (x, 1)`. Parentheses only
//! group, there is no one-element tuple. `f x + 1` is `(f x) + 1`; `a + b` is the builtin
//! `add a b` whatever `add` is bound to, `-a` is `neg a`. `x = v; body` is `(x => body) v`,
//! `x : T = v; body` is `(x => body) (v : T)`. `A -> B` is `(_ : A) -> B`.
//! After a dot, `0.1` is two indices: `t.0.1` projects twice.
//!
//! logos lexes, chumsky parses into an `Ast`, `resolve` turns names into de Bruijn indices and
//! free names into the terms of the `Environment`, ariadne renders the errors.
//! Over 300 lines: one grammar and its name resolution.

use nagelfluh_module::Control;

use crate::{
    environment::Environment,
    kernel::{
        Ann, Apply, Boxed, Float, Hint, Int, LabelProject, Labelled, Lam, LamOf, Lit, Param, Pi,
        Project, Term, Tup,
    },
    knob::Knob,
};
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
    /// Digits, a point, digits. Kept as text: after a dot it is two indices.
    #[regex(r"[0-9]+\.[0-9]+")]
    Float(&'s str),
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
    #[token("=")]
    Assign,
    #[token(":")]
    Colon,
    #[token("->")]
    #[token("→")]
    To,
    #[token(";")]
    Semicolon,
    #[token("+")]
    Plus,
    #[token("-")]
    Minus,
    #[token("*")]
    Star,
    #[token("/")]
    Slash,
    #[token("{")]
    OpenBox,
    #[token("}")]
    CloseBox,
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
            Tok::Float(x) => write!(f, "{x}"),
            Tok::Assign => write!(f, "="),
            Tok::Colon => write!(f, ":"),
            Tok::OpenBox => write!(f, "{{"),
            Tok::CloseBox => write!(f, "}}"),
            Tok::To => write!(f, "->"),
            Tok::Semicolon => write!(f, ";"),
            Tok::Plus => write!(f, "+"),
            Tok::Minus => write!(f, "-"),
            Tok::Star => write!(f, "*"),
            Tok::Slash => write!(f, "/"),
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

/// A value written in a knob's overrides.
#[derive(Clone)]
enum Override<'s> {
    Number(f32),
    Text(&'s str),
}

/// The control a knob's overrides give; an unknown field is an error.
fn knob_overrides(overrides: &[(&str, Override)]) -> Result<Control, ()> {
    let mut control = Control::default();
    for (field, value) in overrides {
        match (*field, value) {
            ("min", Override::Number(x)) => control.minimum = Some(*x),
            ("max", Override::Number(x)) => control.maximum = Some(*x),
            ("step", Override::Number(x)) => control.step = Some(*x),
            ("unit", Override::Text(t)) => control.unit = Some((*t).to_owned()),
            ("label", Override::Text(t)) => control.label = Some((*t).to_owned()),
            _ => return Err(()),
        }
    }
    Ok(control)
}

/// What follows a dot: positions, or a label.
enum Step<'s> {
    Positions(Vec<Ast<'s>>),
    Label(&'s str, SimpleSpan),
}

/// A parsed term with its names unresolved. A name keeps its span for error messages.
enum Ast<'s> {
    /// `knob 0.3 (min: 0.0, ..)`: the literal, whether it is whole, its span, the overrides.
    Knob(f32, bool, SimpleSpan, Vec<(&'s str, Override<'s>)>),
    Name(&'s str, SimpleSpan),
    Nat(i64),
    Float(f32),
    Lit(&'s str),
    Lam(&'s str, SimpleSpan, Box<Ast<'s>>),
    /// A builtin named by an operator, resolved in the environment whatever is in scope.
    Builtin(&'static str, SimpleSpan),
    /// `name : type = value; body`, the type optional.
    /// The name, its span, the stated type, the value, the body; then the value's span and the
    /// whole statement's.
    Def(
        &'s str,
        SimpleSpan,
        Option<Box<Ast<'s>>>,
        Box<Ast<'s>>,
        Box<Ast<'s>>,
        SimpleSpan,
        SimpleSpan,
    ),
    /// The body after the last definition, and its span.
    Result(Box<Ast<'s>>, SimpleSpan),
    /// `(name : type) => body`.
    LamOf(&'s str, SimpleSpan, Box<Ast<'s>>, Box<Ast<'s>>),
    /// `(name : domain) -> codomain`; `A -> B` has no name.
    Pi(Option<&'s str>, SimpleSpan, Box<Ast<'s>>, Box<Ast<'s>>),
    /// A function, an argument, and the argument's span when it was written as one.
    App(Box<Ast<'s>>, Box<Ast<'s>>, Option<SimpleSpan>),
    Tup(Vec<Ast<'s>>),
    Proj(Box<Ast<'s>>, Box<Ast<'s>>),
    /// `t.label`.
    Field(Box<Ast<'s>>, &'s str, SimpleSpan),
    /// `{e}`.
    Boxed(Box<Ast<'s>>, SimpleSpan),
    /// `label: e`.
    Labelled(&'s str, SimpleSpan, Box<Ast<'s>>),
}

impl<'s> Ast<'s> {
    fn name(x: &'s str, span: SimpleSpan) -> Self {
        Ast::Name(x, span)
    }

    fn lam(x: &'s str, span: SimpleSpan, body: Self) -> Self {
        Ast::Lam(x, span, Box::new(body))
    }

    /// An operator: the builtin applied to its operands.
    fn op(
        (name, span): (&'static str, SimpleSpan),
        operands: impl IntoIterator<Item = Self>,
    ) -> Self {
        operands
            .into_iter()
            .fold(Ast::Builtin(name, span), Ast::app)
    }

    fn app(f: Self, a: Self) -> Self {
        Ast::App(Box::new(f), Box::new(a), None)
    }

    fn tup(c: Vec<Self>) -> Self {
        Ast::Tup(c)
    }

    fn proj(tuple: Self, index: Self) -> Self {
        Ast::Proj(Box::new(tuple), Box::new(index))
    }
}

/// Over 60 lines: one grammar, a rule per line, read top to bottom as the table above.
fn grammar<'t, 's: 't, I>() -> impl Parser<'t, I, Ast<'s>, extra::Err<Rich<'t, Tok<'s>>>>
where
    I: ValueInput<'t, Token = Tok<'s>, Span = SimpleSpan>,
{
    recursive(|term| {
        let ident = select! { Tok::Name(n) => n }.labelled("name");

        let name = ident.map_with(|n, e| Ast::name(n, e.span()));

        let nat = select! { Tok::Nat(n) => Ast::Nat(n) }.labelled("number");

        let float = select! { Tok::Float(x) => x }
            .try_map(|x: &str, span| {
                x.parse()
                    .map(Ast::Float)
                    .map_err(|_| Rich::custom(span, "not a number"))
            })
            .labelled("number");

        let lit = select! { Tok::Lit(s) => Ast::Lit(s) }.labelled("string");

        let lam = ident
            .map_with(|x, e| (x, e.span()))
            .then_ignore(just(Tok::Arrow))
            .then(term.clone())
            .map(|((x, span), body)| Ast::lam(x, span, body))
            .labelled("lambda");

        // `(x : A)`, the binder of a typed λ or a Π.
        let binder = ident
            .map_with(|x, e| (x, e.span()))
            .then_ignore(just(Tok::Colon))
            .then(term.clone().try_map(|ty: Ast<'s>, span| match ty {
                // `(x: a, y: b)` is a record, not a binder.
                Ast::Tup(_) => Err(Rich::custom(span, "a record")),
                Ast::Result(body, _) if matches!(*body, Ast::Tup(_)) => {
                    Err(Rich::custom(span, "a record"))
                }
                ty => Ok(ty),
            }))
            .delimited_by(just(Tok::Open), just(Tok::Close));

        let typed_lam = binder
            .clone()
            .then_ignore(just(Tok::Arrow))
            .then(term.clone())
            .map(|(((x, span), ty), body)| Ast::LamOf(x, span, Box::new(ty), Box::new(body)))
            .labelled("lambda");

        let pi = binder
            .then_ignore(just(Tok::To))
            .then(term.clone())
            .map(|(((x, span), ty), body)| Ast::Pi(Some(x), span, Box::new(ty), Box::new(body)))
            .labelled("function type");

        let unit = just(Tok::Open)
            .then(just(Tok::Close))
            .map(|_| Ast::tup(Vec::new()));

        let paren = term.clone().delimited_by(just(Tok::Open), just(Tok::Close));

        let boxed = term
            .clone()
            .delimited_by(just(Tok::OpenBox), just(Tok::CloseBox))
            .map_with(|e, x| Ast::Boxed(Box::new(e), x.span()));

        // `lam` goes before `name` and `unit` before `paren`: both pairs start with the same
        // token, and `choice` takes the first alternative that succeeds.
        // `knob` and a literal, then optionally `(min: .., max: .., step: .., unit: "..")`.
        let number = select! {
            Tok::Float(x) => (x.parse::<f32>().unwrap_or(0.0), false),
            Tok::Nat(n) => (n as f32, true),
        }
        .map_with(|(x, whole), e| (x, whole, e.span()));
        let override_value = choice((
            number.map(|(x, _, _)| Override::Number(x)),
            select! { Tok::Lit(s) => Override::Text(s) },
        ));
        let overrides = ident
            .then_ignore(just(Tok::Colon))
            .then(override_value)
            .separated_by(just(Tok::Comma))
            .collect::<Vec<_>>()
            .delimited_by(just(Tok::Open), just(Tok::Close));
        // A knob's literal may be negative: `knob -0.5`, the minus inside its span.
        let signed = just(Tok::Minus).or_not().then(number).map_with(
            |(minus, (x, whole, _)), e| match minus {
                Some(_) => (-x, whole, e.span()),
                None => (x, whole, e.span()),
            },
        );
        let knob = select! { Tok::Name("knob") => () }
            .ignore_then(signed)
            .then(overrides.or_not())
            .map(|((x, whole, span), overrides)| {
                Ast::Knob(x, whole, span, overrides.unwrap_or_default())
            })
            .labelled("knob");

        let primary = choice((
            knob,
            float,
            nat,
            lit,
            typed_lam,
            pi,
            lam,
            name,
            unit,
            paren.clone(),
            boxed,
        ))
        .boxed();

        // A float after a dot is two indices.
        let split = select! { Tok::Float(x) => x }.map(|x: &str| {
            x.split('.')
                .map(|i| Ast::Nat(i.parse().unwrap_or(i64::MAX)))
                .collect::<Vec<_>>()
        });

        // After a dot: positions, a label, or a computed position in parentheses.
        let index = choice((
            nat.map(|i| Step::Positions(vec![i])),
            split.map(Step::Positions),
            ident.map_with(|l, e| Step::Label(l, e.span())),
            paren.map(|i| Step::Positions(vec![i])),
        ));

        let proj = primary.foldl(
            just(Tok::Dot).ignore_then(index).repeated(),
            |tuple, step| match step {
                Step::Positions(indices) => indices.into_iter().fold(tuple, Ast::proj),
                Step::Label(label, span) => Ast::Field(Box::new(tuple), label, span),
            },
        );

        let proj = proj.boxed();
        let app = proj
            .clone()
            .foldl(
                proj.map_with(|a, e| (a, e.span())).repeated(),
                |f, (a, span)| Ast::App(Box::new(f), Box::new(a), Some(span)),
            )
            .boxed();

        let operator =
            |tok, builtin: &'static str| just(tok).map_with(move |_, e| (builtin, e.span()));

        let unary = operator(Tok::Minus, "neg")
            .repeated()
            .foldr(app, |neg, a| Ast::op(neg, [a]));

        let product = unary.clone().foldl(
            choice((operator(Tok::Star, "mul"), operator(Tok::Slash, "div")))
                .then(unary)
                .repeated(),
            |a, (op, b)| Ast::op(op, [a, b]),
        );

        let sum = product.clone().foldl(
            choice((operator(Tok::Plus, "add"), operator(Tok::Minus, "sub")))
                .then(product)
                .repeated(),
            |a, (op, b)| Ast::op(op, [a, b]),
        );

        let sum = sum.boxed();
        // Right associative: `A -> B -> C` is `A -> (B -> C)`.
        let arrow = sum
            .clone()
            .then(
                just(Tok::To)
                    .map_with(|_, e| e.span())
                    .then(sum)
                    .repeated()
                    .collect::<Vec<_>>(),
            )
            .map(|(first, rest)| {
                let (spans, mut terms): (Vec<SimpleSpan>, Vec<Ast>) = rest.into_iter().unzip();
                terms.insert(0, first);
                let mut spans = spans;
                let mut result = terms.pop().expect("one part at least");
                while let (Some(domain), Some(span)) = (terms.pop(), spans.pop()) {
                    result = Ast::Pi(None, span, Box::new(domain), Box::new(result));
                }
                result
            })
            .boxed();

        let element = ident
            .map_with(|l, e| (l, e.span()))
            .then_ignore(just(Tok::Colon))
            .then(arrow.clone())
            .map(|((label, span), e)| Ast::Labelled(label, span, Box::new(e)))
            .or(arrow);

        let tuple = element
            .separated_by(just(Tok::Comma))
            .at_least(1)
            .collect()
            .map(|mut c: Vec<Ast>| {
                if c.len() == 1 {
                    c.remove(0)
                } else {
                    Ast::tup(c)
                }
            });

        let def = ident
            .map_with(|x, e| (x, e.span()))
            .then(just(Tok::Colon).ignore_then(term.clone()).or_not())
            .then_ignore(just(Tok::Assign))
            .then(term.clone().map_with(|v, e| (v, e.span())))
            .then_ignore(just(Tok::Semicolon))
            .map_with(|definition, e| (definition, e.span()))
            .labelled("definition");

        let result = tuple.map_with(|body, e| Ast::Result(Box::new(body), e.span()));
        def.repeated().foldr(
            result,
            |((((x, span), ty), (value, value_span)), statement), body| {
                Ast::Def(
                    x,
                    span,
                    ty.map(Box::new),
                    Box::new(value),
                    Box::new(body),
                    value_span,
                    statement,
                )
            },
        )
    })
}

/// A syntax error, or a name that is bound nowhere: what and where, as a byte range.
#[derive(Debug, Clone, PartialEq)]
pub struct SyntaxError {
    pub message: String,
    pub span: std::ops::Range<usize>,
}

/// Where the parts of a program are written: its top-level definitions in order and its
/// result, as byte ranges of the source. What a rewrite of the text needs.
#[derive(Debug, Clone, PartialEq)]
pub struct Outline {
    pub definitions: Vec<OutlineDefinition>,
    /// The result after the last definition.
    pub result: std::ops::Range<usize>,
    /// The result's call, if it is one application of a name.
    pub result_call: Option<Call>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct OutlineDefinition {
    pub name: String,
    pub name_span: std::ops::Range<usize>,
    pub value_span: std::ops::Range<usize>,
    /// From the name to the semicolon.
    pub statement_span: std::ops::Range<usize>,
    /// The value's call, if it is one application of a name.
    pub call: Option<Call>,
}

/// A name applied to arguments, each written where its span says.
#[derive(Debug, Clone, PartialEq)]
pub struct Call {
    pub head: String,
    pub head_span: std::ops::Range<usize>,
    pub arguments: Vec<std::ops::Range<usize>>,
}

/// The outline of a source.
pub fn outline(src: &str) -> Result<Outline, Vec<SyntaxError>> {
    let ast = parsed(src)?;
    let mut definitions = Vec::new();
    let mut at = &ast;
    while let Ast::Def(name, span, _, value, body, value_span, statement) = at {
        definitions.push(OutlineDefinition {
            name: (*name).to_owned(),
            name_span: span.into_range(),
            value_span: value_span.into_range(),
            statement_span: statement.into_range(),
            call: call_of(value),
        });
        at = body;
    }
    let (result, result_call) = match at {
        Ast::Result(body, span) => (span.into_range(), call_of(body)),
        _ => (src.len()..src.len(), None),
    };
    Ok(Outline {
        definitions,
        result,
        result_call,
    })
}

/// The syntax of a source, names unresolved.
fn parsed(src: &str) -> Result<Ast<'_>, Vec<SyntaxError>> {
    let tokens = Tok::lexer(src)
        .spanned()
        .map(|(tok, span)| (tok.unwrap_or(Tok::Error), SimpleSpan::from(span)));
    let input = Stream::from_iter(tokens).map((src.len()..src.len()).into(), |x| x);
    grammar().parse(input).into_result().map_err(|errs| {
        errs.iter()
            .map(|e| SyntaxError {
                message: e.to_string(),
                span: e.span().into_range(),
            })
            .collect::<Vec<_>>()
    })
}

/// Where the top-level definition `name` is written: its own name and every use it reaches. A
/// parameter, an inner definition or a later top-level definition of the same name hides it
/// beneath; a record's label and a field after a dot are not uses.
pub fn uses_of(src: &str, name: &str) -> Result<Vec<std::ops::Range<usize>>, Vec<SyntaxError>> {
    let ast = parsed(src)?;
    let mut uses = Vec::new();
    Uses { name, found: false }.walk(&ast, true, false, &mut uses);
    uses.sort_by_key(|span| span.start);
    Ok(uses)
}

/// The walk of `uses_of`: whether the definition has been met.
struct Uses<'n> {
    name: &'n str,
    found: bool,
}

impl Uses<'_> {
    fn walk(&mut self, ast: &Ast, top: bool, hidden: bool, out: &mut Vec<std::ops::Range<usize>>) {
        let name = self.name;
        let hides = |x: &str| hidden || x == name;
        match ast {
            Ast::Name(x, span) => {
                if *x == self.name && !hidden && self.found {
                    out.push(span.into_range());
                }
            }
            Ast::Lam(x, _, body) => self.walk(body, false, hides(x), out),
            Ast::LamOf(x, _, ty, body) => {
                self.walk(ty, false, hidden, out);
                self.walk(body, false, hides(x), out);
            }
            Ast::Pi(x, _, domain, codomain) => {
                self.walk(domain, false, hidden, out);
                self.walk(codomain, false, x.is_some_and(hides), out);
            }
            Ast::Def(x, span, ty, value, body, _, _) => {
                if let Some(ty) = ty {
                    self.walk(ty, false, hidden, out);
                }
                self.walk(value, false, hidden, out);
                let target = top && *x == self.name && !self.found;
                if target {
                    self.found = true;
                    out.push(span.into_range());
                }
                let hidden = hidden || (*x == self.name && !target);
                self.walk(body, top, hidden, out);
            }
            Ast::Result(body, _) | Ast::Boxed(body, _) | Ast::Labelled(_, _, body) => {
                self.walk(body, false, hidden, out)
            }
            Ast::Field(record, _, _) => self.walk(record, false, hidden, out),
            Ast::App(f, a, _) | Ast::Proj(f, a) => {
                self.walk(f, false, hidden, out);
                self.walk(a, false, hidden, out);
            }
            Ast::Tup(elements) => {
                for element in elements {
                    self.walk(element, false, hidden, out);
                }
            }
            Ast::Knob(..) | Ast::Nat(_) | Ast::Float(_) | Ast::Lit(_) | Ast::Builtin(..) => {}
        }
    }
}

/// The call an expression is, if it applies a name to arguments written one by one.
fn call_of(ast: &Ast) -> Option<Call> {
    let ast = match ast {
        Ast::Result(body, _) => body,
        other => other,
    };
    let mut arguments = Vec::new();
    let mut head = ast;
    while let Ast::App(function, _, span) = head {
        arguments.insert(0, span.as_ref()?.into_range());
        head = function;
    }
    match head {
        Ast::Name(name, span) if !arguments.is_empty() => Some(Call {
            head: (*name).to_owned(),
            head_span: span.into_range(),
            arguments,
        }),
        _ => None,
    }
}

/// Parses `src` with the names of `environment`. `None` for a source with no term in it.
pub fn parse_in(src: &str, environment: &Environment) -> Result<Option<Term>, Vec<SyntaxError>> {
    let tokens = Tok::lexer(src)
        .spanned()
        .map(|(tok, span)| (tok.unwrap_or(Tok::Error), SimpleSpan::from(span)));
    let input = Stream::from_iter(tokens).map((src.len()..src.len()).into(), |x| x);

    let ast = grammar()
        .or_not()
        .parse(input)
        .into_result()
        .map_err(|errs| {
            errs.iter()
                .map(|e| SyntaxError {
                    message: e.to_string(),
                    span: e.span().into_range(),
                })
                .collect::<Vec<_>>()
        })?;
    ast.map(|ast| {
        resolve(&ast, &mut Vec::new(), environment).map_err(|span| {
            vec![SyntaxError {
                message: "unbound name".into(),
                span: span.into_range(),
            }]
        })
    })
    .transpose()
}

/// Parses `src` with the standard builtins and no features; errors come rendered for a terminal.
pub fn parse(src: &str) -> Result<Option<Term>, String> {
    parse_in(src, &Environment::new(&[])).map_err(|errs| {
        report(
            src,
            errs.into_iter()
                .map(|e| (SimpleSpan::from(e.span), e.message)),
        )
    })
}

/// Renders errors at byte ranges of `src` for a terminal.
pub fn render(
    src: &str,
    errors: impl IntoIterator<Item = (std::ops::Range<usize>, String)>,
) -> String {
    report(
        src,
        errors
            .into_iter()
            .map(|(span, message)| (SimpleSpan::from(span), message)),
    )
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
fn resolve<'s>(
    ast: &Ast<'s>,
    scope: &mut Vec<&'s str>,
    environment: &Environment,
) -> Result<Term, SimpleSpan> {
    let resolve = |ast: &Ast<'s>, scope: &mut Vec<&'s str>| resolve(ast, scope, environment);
    Ok(match ast {
        Ast::Name(n, span) => match scope.iter().rev().position(|b| b == n) {
            Some(i) => Term::new(Param(i as i32), ()),
            None if *n == crate::hole::HOLE => Term::new(
                crate::hole::Hole(Hint::new(crate::hole::HOLE, span.into_range())),
                (),
            ),
            None => environment.lookup(n, span.into_range()).ok_or(*span)?,
        },
        Ast::Builtin(n, span) => environment.lookup(n, span.into_range()).ok_or(*span)?,
        Ast::Nat(n) => Term::new(Int(*n), ()),
        Ast::Float(x) => Term::new(Float(*x), ()),
        Ast::Knob(value, whole, span, overrides) => {
            let hint = Hint::new("knob", span.into_range());
            let overrides = knob_overrides(overrides).map_err(|_| *span)?;
            Term::new(
                Knob {
                    value: *value,
                    whole: *whole,
                    overrides,
                    hint,
                },
                (),
            )
        }
        Ast::Lit(s) => Term::new(Lit(s.to_string()), ()),
        Ast::Lam(x, span, body) => {
            scope.push(*x);
            let body = resolve(body, scope);
            scope.pop();
            Term::new(Lam(Hint::new(x, span.into_range())), body?)
        }
        Ast::Result(body, _) => resolve(body, scope)?,
        Ast::Def(x, span, ty, value, body, _, _) => {
            let value = resolve(value, scope)?;
            let value = match ty {
                Some(ty) => {
                    let ty = resolve(ty, scope)?;
                    Term::new(Ann(Hint::new(x, span.into_range())), (value, ty))
                }
                None => value,
            };
            scope.push(*x);
            let body = resolve(body, scope);
            scope.pop();
            let function = Term::new(Lam(Hint::new(x, span.into_range())), body?);
            Term::new(Apply::default(), (function, [value]))
        }
        Ast::LamOf(x, span, ty, body) => {
            let ty = resolve(ty, scope)?;
            scope.push(*x);
            let body = resolve(body, scope);
            scope.pop();
            let hint = Hint::new(x, span.into_range());
            Term::new(LamOf(hint.clone()), (ty, Term::new(Lam(hint), body?)))
        }
        Ast::Pi(x, span, domain, codomain) => {
            let domain = resolve(domain, scope)?;
            scope.push(x.unwrap_or(""));
            let codomain = resolve(codomain, scope);
            scope.pop();
            let hint = Hint::new(x.unwrap_or("_"), span.into_range());
            Term::new(Pi(hint.clone()), (domain, Term::new(Lam(hint), codomain?)))
        }
        Ast::App(l, r, _) => {
            Term::new(Apply::default(), (resolve(l, scope)?, [resolve(r, scope)?]))
        }
        Ast::Tup(c) => Term::new(
            Tup,
            c.iter()
                .map(|c| resolve(c, scope))
                .collect::<Result<Vec<_>, SimpleSpan>>()?,
        ),
        Ast::Field(tuple, label, span) => {
            let hint = Hint::new(label, span.into_range());
            let label = (*label).into();
            Term::new(LabelProject { label, hint }, [resolve(tuple, scope)?])
        }
        Ast::Boxed(contents, span) => Term::new(
            Boxed(Hint::new("{}", span.into_range())),
            [resolve(contents, scope)?],
        ),
        Ast::Labelled(label, span, contents) => {
            let hint = Hint::new(label, span.into_range());
            let label = (*label).into();
            Term::new(Labelled { label, hint }, [resolve(contents, scope)?])
        }
        Ast::Proj(l, r) => Term::new(
            Project::default(),
            (resolve(l, scope)?, [resolve(r, scope)?]),
        ),
    })
}
