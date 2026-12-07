//! The formatter: a file or a term written again from its syntax tree, laid out to a width
//! (`layout.rs`). Precedence decides the parentheses, except that a tuple keeps its own; the
//! heads of a curried function stay on one line, their domains whole; a statement that does not
//! fit puts its value on the next line, unless the value is a function or opens a bracket.
//! Numbers keep their spelling, texts are written with the four escapes, `->` stays `->`.
//!
//! Comments are kept where they stand between statements, between the parts of a tuple or a
//! sum, and at the end of such a line; a statement with a comment anywhere else is kept as it
//! is written, so nothing written is lost. One blank line is kept where there was any.
//!
//! Over 300 lines: one printer, a rule per construct of the syntax.

use chumsky::Parser;

use super::{
    REPETITION, SyntaxError,
    grammar::{self, ASCRIBED, Ast, BINARY, File, Level, NEGATION, Provided, Qualifier, Statement},
    input,
    layout::{Doc, cat, flat, group, nest, render, text},
    lex::{Token, quoted, with_comments},
    syntax_errors,
};

/// The width a file is laid out to.
pub const WIDTH: usize = 100;

/// The columns a part on a line of its own is indented by.
const INDENT: usize = 4;

/// `source`, a file, formatted; its syntax errors when it has any.
pub fn format_file(source: &str) -> Result<String, Vec<SyntaxError>> {
    let file = grammar::file_grammar()
        .parse(input(source))
        .into_result()
        .map_err(syntax_errors)?;
    let mut printer = Printer::new(source);
    let doc = printer.file(&file);
    Ok(render(&doc, WIDTH))
}

/// `source`, a term, formatted to `width`; its syntax errors when it has any.
pub fn format_term(source: &str, width: usize) -> Result<String, Vec<SyntaxError>> {
    let ast = grammar::term_grammar()
        .parse(input(source))
        .into_result()
        .map_err(syntax_errors)?;
    let mut printer = Printer::new(source);
    let doc = printer.body(&ast, At::TOP);
    Ok(render(&doc, width))
}

/// `source`, the text of a value written with more parentheses than it needs, laid out to
/// `width` with those it needs: a tuple keeps its own only as a part of a sum or a meet.
/// `None` when the text is not a term.
pub(super) fn format_value(source: &str, width: usize) -> Option<String> {
    let opens = |byte: &u8| matches!(byte, b'(' | b'{' | b':' | b'=' | b'.');
    let nesting = source.bytes().filter(opens).count();
    if nesting > MAX_LAID_OUT_NESTING {
        return None;
    }
    // The parser and the layout go as deep as the text nests, on a stack of their own.
    stacker::grow((nesting + 1) * STACK_PER_NESTING, || {
        let ast = grammar::term_grammar()
            .parse(input(source))
            .into_result()
            .ok()?;
        Some(written(&as_needed(ast, false), width))
    })
}

/// The most brackets, labels and binders a printed value may have and still be laid out; a
/// value with more is left as it is written, with every parenthesis.
const MAX_LAID_OUT_NESTING: usize = 8192;

/// The stack one level of nesting may take to be parsed and laid out.
const STACK_PER_NESTING: usize = 64 * 1024;

/// `ast` with the parentheses of its tuples and labels left to precedence, except those of a
/// tuple that is a part of a sum or a meet when `part` says this one is. Over 60 lines: one
/// arm per construct.
fn as_needed<'s>(ast: Ast<'s>, part: bool) -> Ast<'s> {
    #[allow(clippy::boxed_local)] // a part of a tree is a box; taking it so keeps each arm short
    fn inside<'s>(ast: Box<Ast<'s>>) -> Box<Ast<'s>> {
        Box::new(as_needed(*ast, false))
    }
    fn each<'s>(parts: Vec<Ast<'s>>, part: bool) -> Vec<Ast<'s>> {
        parts.into_iter().map(|p| as_needed(p, part)).collect()
    }
    nagelfluh_core::deep(|| match ast {
        Ast::Number(..)
        | Ast::Text(..)
        | Ast::Name(..)
        | Ast::Levelled(..)
        | Ast::Bare(..)
        | Ast::Use(..) => ast,
        Ast::Boxed(a) => Ast::Boxed(inside(a)),
        Ast::Lift(a) => Ast::Lift(inside(a)),
        Ast::Lower(a) => Ast::Lower(inside(a)),
        Ast::Mu(name, body, span) => Ast::Mu(name, inside(body), span),
        Ast::Given(a, span) => Ast::Given(inside(a), span),
        Ast::Lambda {
            parameter,
            domain,
            body,
            span,
            arrow,
            domain_span,
        } => Ast::Lambda {
            parameter,
            domain: domain.map(inside),
            body: inside(body),
            span,
            arrow,
            domain_span,
        },
        Ast::Apply(function, argument, span) => {
            Ast::Apply(inside(function), inside(argument), span)
        }
        Ast::Operator(name, span, operands) => Ast::Operator(name, span, each(operands, false)),
        Ast::Project(a, position, span) => Ast::Project(inside(a), position, span),
        Ast::Get(a, label, span) => Ast::Get(inside(a), label, span),
        Ast::Field(label, content, span, _) => Ast::Field(label, inside(content), span, false),
        Ast::Tuple(parts, written) => {
            let keeps = written && part && parts.len() > 1;
            Ast::Tuple(each(parts, false), keeps)
        }
        Ast::Sum(parts) => Ast::Sum(each(parts, true)),
        Ast::Meet(parts) => Ast::Meet(each(parts, true)),
        Ast::Define(statement, body) => {
            let mut statement = *statement;
            statement.value = as_needed(statement.value, false);
            Ast::Define(Box::new(statement), inside(body))
        }
    })
}

/// `ast`, which has no source and so no comments, laid out to `width`; the statements of a
/// body share a line where they fit.
pub(super) fn written(ast: &Ast, width: usize) -> String {
    let mut printer = Printer::new("");
    printer.between = Doc::Line;
    let doc = printer.body(ast, At::TOP);
    render(&doc, width)
}

/// How loosely a construct binds, loosest first, as in the grammar.
const TOP: u8 = 0;
const SUM: u8 = 1;
const MEET: u8 = 2;
const TUPLE: u8 = 3;
const ELEMENT: u8 = 4;
const ARROW: u8 = 5;
const ADD: u8 = 6;
const MUL: u8 = 7;
const UNARY: u8 = 8;
const APP: u8 = 9;
const PROJ: u8 = 10;
const PRIMARY: u8 = 11;

/// Where a term is written: the loosest construct it may be without parentheses, and whether
/// nothing of its own level follows it, which a function, whose body reaches to the right as
/// far as it can, needs.
#[derive(Clone, Copy)]
struct At {
    level: u8,
    open: bool,
}

impl At {
    const TOP: At = At {
        level: TOP,
        open: true,
    };

    fn new(level: u8, open: bool) -> At {
        At { level, open }
    }
}

/// A comment and whether it ends a line of code.
struct Comment<'s> {
    start: usize,
    text: &'s str,
    trailing: bool,
}

struct Printer<'s> {
    source: &'s str,
    comments: Vec<Comment<'s>>,
    /// The code tokens, in order.
    code: Vec<(Token<'s>, std::ops::Range<usize>)>,
    /// Where each token, comments too, ends, in order.
    ends: Vec<usize>,
    /// The first comment not written yet.
    next: usize,
    /// What separates the statements of a body: a new line in a file, a line break where the
    /// body does not fit in a value.
    between: Doc,
}

impl<'s> Printer<'s> {
    fn new(source: &'s str) -> Printer<'s> {
        let mut comments = Vec::new();
        let mut code = Vec::new();
        let mut ends = Vec::new();
        let mut last_end = None;
        for (token, span) in with_comments(source) {
            match token {
                Token::Comment(written) => {
                    let after_code =
                        last_end.is_some_and(|end| !source[end..span.start].contains('\n'));
                    comments.push(Comment {
                        start: span.start,
                        text: written.trim_end(),
                        trailing: after_code,
                    });
                }
                token => code.push((token, span.clone())),
            }
            ends.push(span.end);
            last_end = Some(span.end);
        }
        Printer {
            source,
            comments,
            code,
            ends,
            next: 0,
            between: Doc::Hard,
        }
    }

    fn file(&mut self, file: &File) -> Doc {
        let mut docs = Vec::new();
        let mut first = true;
        for statement in &file.statements {
            docs.push(self.before(Some(statement.whole.start), first));
            docs.push(self.statement(statement));
            first = false;
        }
        if let Some(provided) = &file.provided {
            docs.push(self.before(Some(provided.whole.start), first));
            docs.push(self.provided(provided));
            first = false;
        }
        docs.push(self.end(first));
        docs.push(Doc::Hard);
        cat(docs)
    }

    /// The comments after the last statement, each on a line of its own unless it ends the
    /// line of the statement.
    fn end(&mut self, first: bool) -> Doc {
        let mut docs = Vec::new();
        let mut written = !first;
        for comment in self.take(self.source.len()) {
            if comment.trailing && written {
                docs.extend([text(" "), text(comment.text), Doc::Force]);
                continue;
            }
            if written {
                docs.push(Doc::Hard);
                if self.blank_before(comment.start) {
                    docs.push(Doc::Hard);
                }
            }
            docs.push(text(comment.text));
            written = true;
        }
        cat(docs)
    }

    /// What comes before the statement or term at `start`: the comments ending the line
    /// before, the new line, a blank line where there was one, and the comments on lines of
    /// their own. Nothing to end at the first.
    fn before(&mut self, start: Option<usize>, first: bool) -> Doc {
        let taken = match start {
            Some(start) => self.take(start),
            None => Vec::new(),
        };
        let mut docs = Vec::new();
        let mut leading = Vec::new();
        for comment in taken {
            match comment.trailing && !first {
                true => docs.extend([text(" "), text(comment.text), Doc::Force]),
                false => leading.push(comment),
            }
        }
        if !first {
            docs.push(self.between.clone());
        }
        let mut written = !first;
        for comment in leading {
            if written && self.blank_before(comment.start) {
                docs.push(Doc::Hard);
            }
            docs.extend([text(comment.text), Doc::Hard]);
            written = true;
        }
        if written && start.is_some_and(|start| self.blank_before(start)) {
            docs.push(Doc::Hard);
        }
        cat(docs)
    }

    /// The comments before `start` that stand at a boundary: nothing but separators between
    /// them and `start`. Stops at the first that does not.
    fn take(&mut self, start: usize) -> Vec<Comment<'s>> {
        let mut taken = Vec::new();
        while let Some(comment) = self.comments.get(self.next)
            && comment.start < start
            && self.only_separators(comment.start, start)
        {
            taken.push(Comment {
                start: comment.start,
                text: comment.text,
                trailing: comment.trailing,
            });
            self.next += 1;
        }
        taken
    }

    fn only_separators(&self, from: usize, to: usize) -> bool {
        let first = self.code.partition_point(|(_, span)| span.start < from);
        self.code[first..]
            .iter()
            .take_while(|(_, span)| span.start < to)
            .all(|(token, _)| matches!(token, Token::Comma | Token::Bar | Token::Semicolon))
    }

    /// Whether a blank line is written right before `at`.
    fn blank_before(&self, at: usize) -> bool {
        let previous = self.ends.partition_point(|end| *end <= at);
        let from = match previous {
            0 => return false,
            n => self.ends[n - 1],
        };
        self.source[from..at].matches('\n').count() >= 2
    }

    /// `statement`, or as it is written when a comment in it could not be placed.
    fn statement(&mut self, statement: &Statement) -> Doc {
        let first_comment = self.next;
        let doc = match &statement.value {
            Ast::Use(name, _, native) => {
                let native = if *native { "native " } else { "" };
                text(format!("{native}use {name};"))
            }
            value => {
                let qualifier = match statement.qualifier {
                    Qualifier::Public => "",
                    Qualifier::Private => "private ",
                    Qualifier::Intrinsic => "intrinsic ",
                };
                self.bound(&format!("{qualifier}{} =", statement.name), value, ";")
            }
        };
        let end = statement.whole.end;
        let unplaced = self.comments.get(self.next).is_some_and(|c| c.start < end);
        if !unplaced {
            return doc;
        }
        self.next = first_comment;
        while self.comments.get(self.next).is_some_and(|c| c.start < end) {
            self.next += 1;
        }
        self.as_written(&statement.whole)
    }

    /// The source at `span` line by line, its lines after the first indented as far from the
    /// current indent as they were from the column it starts at.
    fn as_written(&self, span: &std::ops::Range<usize>) -> Doc {
        let line_start = self.source[..span.start].rfind('\n').map_or(0, |at| at + 1);
        let column = span.start - line_start;
        let written = &self.source[span.clone()];
        cat(written.split('\n').enumerate().flat_map(|(n, line)| {
            let indent = line.len() - line.trim_start().len();
            let line = text(line[indent.min(column)..].trim_end());
            match n {
                0 => vec![line],
                _ => vec![Doc::Hard, line],
            }
        }))
    }

    fn provided(&mut self, provided: &Provided) -> Doc {
        self.bound("provide", &provided.term, "")
    }

    /// `head value end`: the value on the line of the head when it is a function or opens a
    /// bracket, else on the next line when it does not fit.
    fn bound(&mut self, head: &str, value: &Ast, end: &str) -> Doc {
        let value_doc = self.body(value, At::TOP);
        let hangs = match value {
            Ast::Lambda {
                arrow, parameter, ..
            } => !arrow && *parameter != ASCRIBED,
            Ast::Tuple(parts, written) => *written && parts.len() > 1,
            Ast::Field(.., written) => *written,
            Ast::Boxed(_) => true,
            _ => false,
        };
        match hangs {
            true => cat([text(head), text(" "), value_doc, text(end)]),
            false => group(cat([
                text(head),
                nest(INDENT, cat([Doc::Line, value_doc])),
                text(end),
            ])),
        }
    }

    /// `ast` where statements may come first: each on a line of its own, then the term.
    fn body(&mut self, ast: &Ast, at: At) -> Doc {
        if !(at.level <= SUM && at.open) {
            return self.term(ast, at);
        }
        let mut docs = Vec::new();
        let mut current = ast;
        let mut first = true;
        while let Ast::Define(statement, rest) = current {
            docs.push(self.before(Some(statement.whole.start), first));
            docs.push(self.statement(statement));
            first = false;
            current = rest;
        }
        if !first {
            docs.push(self.before(start(current), false));
        }
        docs.push(self.term(current, at));
        cat(docs)
    }

    /// One term laid out. Over 60 lines: one arm per construct of the syntax.
    fn term(&mut self, ast: &Ast, at: At) -> Doc {
        if needs_parentheses(ast, at) {
            let inside = self.body(ast, At::TOP);
            return cat([text("("), inside, text(")")]);
        }
        match ast {
            Ast::Number(_, level, written, _) => text(format!("{written}{}", at_level(*level))),
            Ast::Text(value, level, _) => text(format!("{}{}", quoted(value), at_level(*level))),
            Ast::Name(name, _) => text(*name),
            Ast::Levelled(name, level, _) => text(format!("{name}@{level}")),
            Ast::Bare(name, level) => text(format!("#{name}{}", at_level(*level))),
            Ast::Use(name, _, _) => text(*name),
            Ast::Boxed(inside) => self.boxed(inside),
            Ast::Lift(inside) => cat([text("lift "), self.term(inside, At::new(UNARY, at.open))]),
            Ast::Lower(inside) => cat([text("lower "), self.term(inside, At::new(UNARY, at.open))]),
            Ast::Mu(name, body, _) => {
                let body = self.body(body, At::new(SUM, at.open));
                group(cat([
                    text(format!("μ {name}.")),
                    nest(INDENT, cat([Doc::Line, body])),
                ]))
            }
            Ast::Given(inside, _) => {
                cat([text("given "), self.term(inside, At::new(PROJ, at.open))])
            }
            Ast::Lambda {
                parameter, arrow, ..
            } => match (*arrow, parameter.is_empty()) {
                (false, _) => self.lambda(ast, at),
                (true, true) => self.arrow(ast, at),
                (true, false) => self.dependent_arrow(ast),
            },
            Ast::Apply(function, argument, _) => match ascribed_type(function) {
                Some(type_of) => self.ascription(argument, type_of, at),
                None => self.application(ast, at),
            },
            Ast::Operator(name, _, operands) => self.operator(ast, name, operands, at),
            Ast::Project(inside, position, _) => cat([
                self.term(inside, At::new(PROJ, false)),
                text(format!(".{position}")),
            ]),
            Ast::Get(inside, label, _) => {
                let inside = self.term(inside, At::new(PROJ, false));
                cat([inside, text(format!(".{label}"))])
            }
            Ast::Field(label, content, _, written) => {
                let open = at.open || *written;
                let field = cat([
                    text(format!("{label}: ")),
                    self.term(content, At::new(ARROW, open)),
                ]);
                match written {
                    true => cat([text("("), field, text(")")]),
                    false => field,
                }
            }
            Ast::Tuple(parts, _) if parts.is_empty() => text("()"),
            Ast::Tuple(parts, true) => {
                let inside = self.parts(parts);
                bracketed("(", inside, ")")
            }
            Ast::Tuple(parts, false) => group(self.parts(parts)),
            Ast::Sum(parts) if parts.is_empty() => text("!"),
            Ast::Sum(parts) => self.joined(parts, "| ", MEET, at),
            Ast::Meet(parts) => self.joined(parts, "& ", TUPLE, at),
            Ast::Define(..) => self.body(ast, at),
        }
    }

    /// The parts of a tuple, each on a line of its own when they do not fit on one.
    fn parts(&mut self, parts: &[Ast]) -> Doc {
        let mut docs = Vec::new();
        for (n, part) in parts.iter().enumerate() {
            let (trailing, leading) = self.split(start(part), n > 0);
            if n > 0 {
                docs.push(text(","));
                docs.extend(trailing);
                docs.push(Doc::Line);
            }
            docs.extend(leading);
            let last = n + 1 == parts.len();
            docs.push(self.term(part, At::new(ELEMENT, last)));
        }
        cat(docs)
    }

    /// The parts of a sum or a meet, each after its `sign` on a line of its own when they do
    /// not fit on one; a part binds at least as tightly as `level`.
    fn joined(&mut self, parts: &[Ast], sign: &'static str, level: u8, at: At) -> Doc {
        let mut docs = Vec::new();
        for (n, part) in parts.iter().enumerate() {
            let last = n + 1 == parts.len();
            let part_doc = |printer: &mut Self| printer.term(part, At::new(level, last && at.open));
            if n == 0 {
                docs.push(part_doc(self));
                continue;
            }
            let (trailing, leading) = self.split(start(part), true);
            docs.extend(trailing);
            docs.push(Doc::Line);
            docs.extend(leading);
            docs.push(text(sign));
            docs.push(part_doc(self));
        }
        group(cat(docs))
    }

    /// The comments before `start` at a boundary: those ending the line before, then those on
    /// lines of their own, each closed by a new line. With no line before (`after_line`
    /// false), every comment is on a line of its own.
    fn split(&mut self, start: Option<usize>, after_line: bool) -> (Vec<Doc>, Vec<Doc>) {
        let Some(start) = start else {
            return (Vec::new(), Vec::new());
        };
        let mut trailing = Vec::new();
        let mut leading = Vec::new();
        for comment in self.take(start) {
            match comment.trailing && after_line {
                true => trailing.extend([text(" "), text(comment.text), Doc::Force]),
                false => leading.extend([text(comment.text), Doc::Hard]),
            }
        }
        (trailing, leading)
    }

    fn boxed(&mut self, inside: &Ast) -> Doc {
        let inside = match inside {
            Ast::Tuple(parts, _) if parts.is_empty() => return text("{}"),
            Ast::Tuple(parts, _) => self.parts(parts),
            Ast::Field(label, content, span, _) => {
                let unwritten = Ast::Field(label, content.clone(), span.clone(), false);
                self.term(&unwritten, At::TOP)
            }
            inside => self.body(inside, At::TOP),
        };
        bracketed("{", inside, "}")
    }

    /// A function and the functions its body is, their heads on one line.
    fn lambda(&mut self, ast: &Ast, at: At) -> Doc {
        let mut heads = Vec::new();
        let mut current = ast;
        while let Ast::Lambda {
            parameter,
            domain,
            body,
            arrow: false,
            ..
        } = current
            && *parameter != ASCRIBED
        {
            if !heads.is_empty() {
                heads.push(text(" => "));
            }
            heads.push(match domain {
                None => text(*parameter),
                Some(domain) => cat([
                    text(format!("({parameter} :: ")),
                    flat(self.term(domain, At::new(SUM, true))),
                    text(")"),
                ]),
            });
            current = body;
        }
        let body = self.body(current, At::new(SUM, at.open));
        group(cat([
            cat(heads),
            text(" =>"),
            nest(INDENT, cat([Doc::Line, body])),
        ]))
    }

    /// `A -> B`, the lambda `(_ :: lift A) => B`.
    fn arrow(&mut self, ast: &Ast, at: At) -> Doc {
        let Ast::Lambda {
            domain: Some(domain),
            body,
            ..
        } = ast
        else {
            unreachable!("an arrow has a domain");
        };
        let domain = self.term(unlifted(domain), At::new(ADD, false));
        let body = self.term(body, At::new(ARROW, at.open));
        group(cat([
            domain,
            text(" ->"),
            nest(INDENT, cat([Doc::Line, body])),
        ]))
    }

    /// `(x :: A) -> B`, the lambda `(x :: lift A) => B`.
    fn dependent_arrow(&mut self, ast: &Ast) -> Doc {
        let Ast::Lambda {
            parameter,
            domain: Some(domain),
            body,
            ..
        } = ast
        else {
            unreachable!("an arrow has a domain");
        };
        let domain = flat(self.term(unlifted(domain), At::new(SUM, true)));
        let body = self.term(body, At::new(ARROW, true));
        group(cat([
            text(format!("({parameter} :: ")),
            domain,
            text(") ->"),
            nest(INDENT, cat([Doc::Line, body])),
        ]))
    }

    fn ascription(&mut self, term: &Ast, type_of: &Ast, at: At) -> Doc {
        let term = self.term(term, At::new(SUM, false));
        let type_of = self.term(type_of, At::new(SUM, at.open));
        group(cat([
            term,
            nest(INDENT, cat([Doc::Line, text(":: "), type_of])),
        ]))
    }

    /// `f a b`: the arguments on lines of their own when they do not fit.
    fn application(&mut self, ast: &Ast, at: At) -> Doc {
        let mut arguments = Vec::new();
        let mut current = ast;
        while let Ast::Apply(function, argument, _) = current
            && ascribed_type(function).is_none()
        {
            arguments.push(&**argument);
            current = function;
        }
        arguments.reverse();
        let function = self.term(current, At::new(PROJ, false));
        let count = arguments.len();
        let arguments = arguments.into_iter().enumerate().map(|(n, argument)| {
            let open = n + 1 == count && at.open;
            cat([Doc::Line, self.term(argument, At::new(PROJ, open))])
        });
        let arguments: Vec<Doc> = arguments.collect();
        group(cat([function, nest(INDENT, cat(arguments))]))
    }

    fn operator(&mut self, ast: &Ast, name: &str, operands: &[Ast], at: At) -> Doc {
        match operands {
            [operand] if name == REPETITION => {
                cat([self.term(operand, At::new(MUL, false)), text("*")])
            }
            [operand] => {
                debug_assert_eq!(name, NEGATION);
                cat([text("-"), self.term(operand, At::new(UNARY, at.open))])
            }
            _ => self.binary(ast, at),
        }
    }

    /// `a + b - c`: the operands after the first on lines of their own when they do not fit.
    fn binary(&mut self, ast: &Ast, at: At) -> Doc {
        let level = level_of(ast);
        let mut rights = Vec::new();
        let mut current = ast;
        while let Ast::Operator(name, _, operands) = current
            && let [left, right] = operands.as_slice()
            && level_of(current) == level
        {
            rights.push((symbol(name), right));
            current = left;
        }
        rights.reverse();
        let first = self.term(current, At::new(level, false));
        let count = rights.len();
        let rights: Vec<Doc> = rights
            .into_iter()
            .enumerate()
            .map(|(n, (symbol, right))| {
                let open = n + 1 == count && at.open;
                let right = self.term(right, At::new(level + 1, open));
                cat([Doc::Line, text(format!("{symbol} ")), right])
            })
            .collect();
        group(cat([first, nest(INDENT, cat(rights))]))
    }
}

/// `inside` between `open` and `close`, broken onto lines of its own when it does not fit.
fn bracketed(open: &str, inside: Doc, close: &str) -> Doc {
    group(cat([
        text(open),
        nest(INDENT, cat([Doc::Break, inside])),
        Doc::Break,
        text(close),
    ]))
}

fn at_level(level: Level) -> String {
    match level {
        0 => String::new(),
        level => format!("@{level}"),
    }
}

/// The type `T` when `function` is the one `e :: T` applies.
pub(super) fn ascribed_type<'a, 's>(function: &'a Ast<'s>) -> Option<&'a Ast<'s>> {
    match function {
        Ast::Lambda {
            parameter,
            domain: Some(type_of),
            ..
        } if *parameter == ASCRIBED => Some(type_of),
        _ => None,
    }
}

/// The written domain of an arrow, whose lambda lifts it.
fn unlifted<'a, 's>(domain: &'a Ast<'s>) -> &'a Ast<'s> {
    match domain {
        Ast::Lift(inside) => inside,
        domain => domain,
    }
}

fn symbol(name: &str) -> &'static str {
    BINARY
        .iter()
        .find(|(found, _, _)| *found == name)
        .map(|(_, written, _)| *written)
        .expect("a binary operator is one of BINARY")
}

fn needs_parentheses(ast: &Ast, at: At) -> bool {
    match ast {
        Ast::Lambda {
            parameter,
            arrow: false,
            ..
        } if *parameter != ASCRIBED => at.level > SUM || !at.open,
        Ast::Lambda {
            parameter,
            arrow: true,
            ..
        } if !parameter.is_empty() => at.level > ARROW,
        Ast::Define(..) | Ast::Mu(..) => at.level > SUM || !at.open,
        ast => level_of(ast) < at.level,
    }
}

/// How loosely `ast` binds, written as it is.
fn level_of(ast: &Ast) -> u8 {
    match ast {
        Ast::Apply(function, ..) if ascribed_type(function).is_some() => TOP,
        Ast::Apply(..) => APP,
        Ast::Lambda { .. } => ARROW,
        Ast::Operator(name, _, operands) => match operands.as_slice() {
            [_] if *name == REPETITION => MUL,
            [_] => UNARY,
            _ => match BINARY.iter().find(|(found, _, _)| found == name) {
                Some((_, _, 1)) => ADD,
                _ => MUL,
            },
        },
        Ast::Lift(_) | Ast::Lower(_) => UNARY,
        Ast::Mu(..) => ARROW,
        Ast::Project(..) | Ast::Get(..) => PROJ,
        Ast::Field(.., true) | Ast::Tuple(_, true) => PRIMARY,
        Ast::Tuple(parts, false) if !parts.is_empty() => TUPLE,
        Ast::Field(..) => ELEMENT,
        Ast::Sum(parts) if parts.len() > 1 => SUM,
        Ast::Meet(_) => MEET,
        Ast::Define(..) => TOP,
        _ => PRIMARY,
    }
}

/// Where `ast` starts in its source, when the tree tells.
fn start(ast: &Ast) -> Option<usize> {
    match ast {
        Ast::Number(.., span) | Ast::Text(.., span) => Some(span.start),
        Ast::Name(_, span)
        | Ast::Levelled(_, _, span)
        | Ast::Use(_, span, _)
        | Ast::Given(_, span)
        | Ast::Field(_, _, span, _)
        | Ast::Mu(_, _, span)
        | Ast::Lambda { span, .. } => Some(span.start),
        Ast::Apply(function, argument, _) => match ascribed_type(function) {
            Some(_) => start(argument),
            None => start(function),
        },
        Ast::Operator(name, span, operands) => match operands.as_slice() {
            [_] if *name == NEGATION => Some(span.start),
            [first, ..] => start(first),
            [] => None,
        },
        Ast::Project(inside, ..) | Ast::Get(inside, ..) => start(inside),
        Ast::Tuple(parts, _) | Ast::Sum(parts) | Ast::Meet(parts) => parts.first().and_then(start),
        Ast::Define(statement, _) => Some(statement.whole.start),
        Ast::Bare(..) | Ast::Boxed(_) | Ast::Lift(_) | Ast::Lower(_) => None,
    }
}
