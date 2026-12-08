//! Where the parts of a file are written, from its syntax tree alone: what an editor rewrites
//! and shows. Each `mod` and `use`, each definition and given (its name, value and whole
//! statement), each argument of an application; a function's parameters and its inside. `uses_of` finds
//! every use a definition's name reaches. Neither resolves names or
//! checks, so both work on a file that does not check; on a file that does not parse they see
//! what the grammar's recovery keeps (`grammar::file_grammar`). Knows the syntax tree and the
//! tokens; nothing of programs. Over 300 lines: one walk over the syntax tree for the outline
//! and one for the uses share the spans' arithmetic.

use chumsky::prelude::*;

use super::{
    SyntaxError,
    grammar::{self, Ast, Binding, Qualifier, Span, Statement, StatementKind},
    input,
    lex::{self, Token},
    syntax_errors,
};

/// The outline of a file. `errors` are its grammar's errors; what they skipped is not in it.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Outline {
    pub uses: Vec<OutlineUse>,
    pub definitions: Vec<OutlineDefinition>,
    pub errors: Vec<SyntaxError>,
}

/// `mod name;`, `native mod name;`, `use a.b;` or `use e.*;`: the name it binds (none for
/// `use e.*`), its kind, and where.
#[derive(Debug, Clone, PartialEq)]
pub struct OutlineUse {
    pub name: String,
    pub kind: StatementKind,
    /// Whether it is the module's native side that is used.
    pub native: bool,
    pub name_span: Span,
    pub statement_span: Span,
}

/// `def name :: T = value;`, `let name = value;` inside a function, or `given name :: T;`: the
/// name, the value (of a given, its type) and the statement to its semicolon.
#[derive(Debug, Clone, PartialEq)]
pub struct OutlineDefinition {
    pub name: String,
    pub kind: StatementKind,
    pub name_span: Span,
    pub statement_span: Span,
    pub value: OutlineValue,
    pub qualifier: Qualifier,
}

/// A value as written: its span; the application it is, when it is one application of a name
/// or a module's member; the function it is, when it is one; the names it reads that it does
/// not bind itself, in order, once each.
#[derive(Debug, Clone, PartialEq)]
pub struct OutlineValue {
    pub span: Span,
    pub call: Option<Call>,
    pub function: Option<OutlineFunction>,
    pub reads: Vec<String>,
}

/// A name, or a module's member `m.f`, applied to arguments written one after another.
#[derive(Debug, Clone, PartialEq)]
pub struct Call {
    /// The name of what is applied, as written (`clamp`, `sdf.box`).
    pub head: String,
    pub head_span: Span,
    /// Where the program places the application: from the head to the last argument.
    pub span: Span,
    pub arguments: Vec<Argument>,
}

/// An argument: where it is written, what it is, the application it is when it is one (an
/// application nested in an argument), and its fields when it is a record written out.
#[derive(Debug, Clone, PartialEq)]
pub struct Argument {
    pub span: Span,
    pub form: ArgumentForm,
    pub call: Option<Box<Call>>,
    pub fields: Vec<(String, Argument)>,
    /// The names it reads that it does not bind, in order, once each.
    pub reads: Vec<String>,
}

/// What an argument is written as.
#[derive(Debug, Clone, PartialEq)]
pub enum ArgumentForm {
    Name(String),
    /// Anything larger.
    Expression,
}

/// A function: its parameters, outermost first, its definitions inside and its result.
#[derive(Debug, Clone, PartialEq)]
pub struct OutlineFunction {
    pub parameters: Vec<OutlineParameter>,
    pub definitions: Vec<OutlineDefinition>,
    pub result: Box<OutlineValue>,
}

/// A parameter and, when it has one, the span of its domain.
#[derive(Debug, Clone, PartialEq)]
pub struct OutlineParameter {
    pub name: String,
    pub domain: Option<Span>,
}

/// The outline of `source`.
pub fn outline(source: &str) -> Outline {
    let (file, errors) = grammar::file_grammar()
        .parse(input(source))
        .into_output_errors();
    let mut outline = Outline {
        errors: syntax_errors(source, errors),
        ..Outline::default()
    };
    let Some(file) = file else {
        return outline;
    };
    let writer = Writer { source };
    for statement in &file.statements {
        match statement.kind() {
            StatementKind::Mod | StatementKind::Use | StatementKind::UseAll => {
                // `use e.*` names no one name: its record stands where the name would.
                let (name, name_span) = match (statement.name(), statement.value()) {
                    (Some(named), _) => (named.name.to_owned(), named.span.clone()),
                    (None, Some(record)) => (String::new(), record.span.clone()),
                    (None, None) => (String::new(), statement.whole.clone()),
                };
                outline.uses.push(OutlineUse {
                    name,
                    kind: statement.kind(),
                    native: matches!(statement.binding, Binding::Mod { native: true, .. }),
                    name_span,
                    statement_span: statement.whole.clone(),
                });
            }
            _ => outline.definitions.push(writer.definition(statement)),
        }
    }
    outline
}

/// Builds the outline's parts; knows the source for spans the tree does not keep.
struct Writer<'a> {
    source: &'a str,
}

impl Writer<'_> {
    /// A statement as a definition: what a given is is its type; a `mod`, which has no value
    /// written, reads nothing and calls nothing, at its name.
    fn definition(&self, statement: &Statement) -> OutlineDefinition {
        let (name, name_span) = match statement.name() {
            Some(named) => (named.name, named.span.clone()),
            None => ("", statement.whole.clone()),
        };
        let written = match &statement.binding {
            Binding::Given { type_of, .. } => Some(type_of),
            _ => statement.value(),
        };
        let value = match written {
            Some(written) => self.value(&written.ast, written.span.clone()),
            None => self.value(
                &Ast::Tuple(Vec::new(), false, name_span.clone()),
                name_span.clone(),
            ),
        };
        OutlineDefinition {
            name: name.to_owned(),
            kind: statement.kind(),
            name_span,
            statement_span: statement.whole.clone(),
            value,
            qualifier: statement.qualifier,
        }
    }

    fn value(&self, ast: &Ast, span: Span) -> OutlineValue {
        let mut reads = Vec::new();
        free_names(ast, &mut Vec::new(), &mut reads);
        OutlineValue {
            call: self.call(ast),
            function: self.function(ast, &span),
            reads,
            span,
        }
    }

    /// The call `ast` is: a name or `m.f` applied to arguments one after another. An
    /// argument's span runs from the end of what is before it to the end of its application,
    /// trimmed.
    fn call(&self, ast: &Ast) -> Option<Call> {
        let mut applications = Vec::new();
        let mut head = ast;
        while let Ast::Apply(function, argument, span) = head {
            applications.push((argument.as_ref(), span.end));
            head = function;
        }
        if applications.is_empty() {
            return None;
        }
        let head_span = match head {
            Ast::Name(_, span) => span.clone(),
            Ast::Get(inside, _, span) if matches!(**inside, Ast::Name(..)) => span.clone(),
            _ => return None,
        };
        let mut before = head_span.end;
        let mut arguments = Vec::new();
        for (argument, end) in applications.into_iter().rev() {
            let span = self.trimmed(before..end);
            before = end;
            arguments.push(self.argument(argument, span));
        }
        let end = arguments.last().map_or(head_span.end, |a| a.span.end);
        Some(Call {
            head: self.source[head_span.clone()].to_owned(),
            span: head_span.start..end,
            head_span,
            arguments,
        })
    }

    /// `span` without the brackets that enclose all of it, however many.
    fn unbracketed(&self, span: Span) -> Span {
        let mut span = self.trimmed(span);
        while self.source[span.clone()].starts_with('(') && self.closes_at_end(&span) {
            span = self.trimmed(span.start + 1..span.end - 1);
        }
        span
    }

    /// Whether the bracket opening `span` closes at its last character.
    fn closes_at_end(&self, span: &Span) -> bool {
        let mut depth = 0usize;
        for (token, at) in self.tokens(span) {
            match token {
                Token::Open => depth += 1,
                Token::Close => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return at.end == span.end;
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// The function `ast` is: its lambdas' parameters, then the definitions of the innermost
    /// body and its result, which is written after them.
    fn function(&self, ast: &Ast, span: &Span) -> Option<OutlineFunction> {
        let mut parameters = Vec::new();
        let mut body = ast;
        let mut body_span = span.clone();
        while let Ast::Lambda {
            parameter,
            body: inside,
            domain_span,
            body_span: inside_span,
            ..
        } = body
            && !parameter.is_empty()
        {
            parameters.push(OutlineParameter {
                name: (*parameter).to_owned(),
                domain: domain_span.clone(),
            });
            body_span = inside_span.clone();
            body = inside;
        }
        if parameters.is_empty() {
            return None;
        }
        let mut definitions = Vec::new();
        let mut result_start = body_span.start;
        while let Ast::Define(statement, rest) = body {
            definitions.push(self.definition(statement));
            result_start = statement.whole.end;
            body = rest;
        }
        // Definitions before the result may be a block in brackets: the result ends inside them.
        let result_end = match definitions.is_empty() {
            true => body_span.end,
            false => self.unbracketed(body_span).end,
        };
        let result_span = self.trimmed(result_start..result_end);
        Some(OutlineFunction {
            parameters,
            definitions,
            result: Box::new(self.value(body, result_span)),
        })
    }

    /// The tokens written in `span`, with spans in the whole source.
    fn tokens(&self, span: &Span) -> Vec<(Token<'_>, Span)> {
        lex::tokens(&self.source[span.clone()])
            .map(|(token, at)| (token, span.start + at.start..span.start + at.end))
            .collect()
    }

    /// `span` without the white space at its ends.
    /// The argument `ast` written at `span`.
    fn argument(&self, ast: &Ast, span: Span) -> Argument {
        let mut reads = Vec::new();
        free_names(ast, &mut Vec::new(), &mut reads);
        Argument {
            form: argument_form(ast),
            call: self.call(ast).map(Box::new),
            fields: self.fields(ast),
            reads,
            span,
        }
    }

    /// The fields of a record written out, each content as an argument written after its
    /// colon.
    fn fields(&self, ast: &Ast) -> Vec<(String, Argument)> {
        let parts = match ast {
            Ast::Tuple(parts, ..) => parts.iter().collect(),
            Ast::Field { .. } => vec![ast],
            _ => return Vec::new(),
        };
        let mut fields = Vec::new();
        for part in parts {
            let Ast::Field {
                label,
                content,
                content_span,
                ..
            } = part
            else {
                return Vec::new();
            };
            fields.push((
                (*label).to_owned(),
                self.argument(content, content_span.clone()),
            ));
        }
        fields
    }

    fn trimmed(&self, span: Span) -> Span {
        let text = &self.source[span.clone()];
        let start = span.start + (text.len() - text.trim_start().len());
        let end = span.end - (text.len() - text.trim_end().len());
        start..end.max(start)
    }
}

fn argument_form(argument: &Ast) -> ArgumentForm {
    match argument {
        Ast::Name(name, _) => ArgumentForm::Name((*name).to_owned()),
        _ => ArgumentForm::Expression,
    }
}

/// The parts of `ast`, each once.
fn children<'a, 's>(ast: &'a Ast<'s>) -> Vec<&'a Ast<'s>> {
    match ast {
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
        Ast::Lambda { domain, body, .. } => domain.iter().map(|d| &**d).chain([&**body]).collect(),
        Ast::Arrow {
            domain, codomain, ..
        } => vec![domain, codomain],
        Ast::Apply(a, b, _) => vec![a, b],
        Ast::Tuple(parts, ..) | Ast::Sum(parts, _) | Ast::Meet(parts, _) => parts.iter().collect(),
        Ast::Define(statement, body) => {
            let written = statement.type_of().into_iter().chain(statement.value());
            written.map(|part| &part.ast).chain([&**body]).collect()
        }
    }
}

/// The names `ast` reads that it does not bind, in order, each once; `bound` holds the names
/// bound around the part being walked.
fn free_names<'s>(ast: &Ast<'s>, bound: &mut Vec<&'s str>, into: &mut Vec<String>) {
    let under = |name: &'s str, inside: &Ast<'s>, bound: &mut Vec<&'s str>, into: &mut Vec<_>| {
        bound.push(name);
        free_names(inside, bound, into);
        bound.pop();
    };
    match ast {
        Ast::Name(name, _) => {
            if !bound.contains(name) && !into.iter().any(|n| n == name) {
                into.push((*name).to_owned());
            }
        }
        Ast::Lambda {
            parameter,
            domain,
            body,
            ..
        } => {
            if let Some(domain) = domain {
                free_names(domain, bound, into);
            }
            under(parameter, body, bound, into);
        }
        Ast::Arrow {
            parameter,
            domain,
            codomain,
            ..
        } => {
            free_names(domain, bound, into);
            match parameter {
                Some(parameter) => under(parameter, codomain, bound, into),
                None => free_names(codomain, bound, into),
            }
        }
        Ast::Mu(name, body, _) => under(name, body, bound, into),
        Ast::Define(statement, body) => {
            for written in statement.type_of().into_iter().chain(statement.value()) {
                free_names(&written.ast, bound, into);
            }
            match statement.name() {
                Some(named) => under(named.name, body, bound, into),
                None => free_names(body, bound, into),
            }
        }
        _ => children(ast)
            .into_iter()
            .for_each(|c| free_names(c, bound, into)),
    }
}

/// Where the first top-level definition `name` is written, its name, and every use it reaches,
/// in order: every name `name` written after it, inside functions and definitions too, since a
/// name is all its definitions in scope and none hides another (`scope.rs`); not a label or a
/// lookup after a dot. Empty when no top-level definition has that name. Works on what the
/// grammar's recovery keeps of a file that does not parse.
pub fn uses_of(source: &str, name: &str) -> Vec<Span> {
    let (file, _) = grammar::file_grammar()
        .parse(input(source))
        .into_output_errors();
    let Some(file) = file else {
        return Vec::new();
    };
    let mut uses = Vec::new();
    let mut found = false;
    for statement in &file.statements {
        if found {
            for written in statement.type_of().into_iter().chain(statement.value()) {
                reached(&written.ast, name, &mut uses);
            }
        } else if let Some(named) = statement.name()
            && named.name == name
            && matches!(statement.kind(), StatementKind::Def | StatementKind::Given)
        {
            found = true;
            uses.push(named.span.clone());
        }
    }
    uses
}

/// Every use of `name` in `ast`.
fn reached(ast: &Ast, name: &str, into: &mut Vec<Span>) {
    match ast {
        Ast::Name(found, span) if *found == name => into.push(span.clone()),
        _ => children(ast)
            .into_iter()
            .for_each(|c| reached(c, name, into)),
    }
}

/// Every name written in `source` as a name, as the lexer reads it: definitions, uses,
/// parameters and names read; not a label (`l: e`) nor a member or label after a dot.
pub fn names_in(source: &str) -> Vec<String> {
    names_written(source)
        .into_iter()
        .map(|(name, _)| name)
        .collect()
}

/// Where `name` is written in `source` as a name, as `names_in` reads names: what binds it
/// inside `source` is not told apart.
pub fn written_as(source: &str, name: &str) -> Vec<Span> {
    let found = names_written(source).into_iter();
    found.filter(|(n, _)| n == name).map(|(_, at)| at).collect()
}

/// Each name written as a name in `source`, with where.
fn names_written(source: &str) -> Vec<(String, Span)> {
    let tokens: Vec<(Token, Span)> = lex::tokens(source).collect();
    let mut names = Vec::new();
    for (position, (token, at)) in tokens.iter().enumerate() {
        let Token::Name(name) = token else {
            continue;
        };
        // The dot of `μ T.` ends the binder; what follows it is no label.
        let binder_dot = position > 2 && matches!(tokens[position - 3].0, Token::Mu(_));
        let after_dot = position > 0 && tokens[position - 1].0 == Token::Dot && !binder_dot;
        let label = tokens.get(position + 1).map(|(t, _)| t) == Some(&Token::Colon);
        if !after_dot && !label {
            names.push(((*name).to_owned(), at.clone()));
        }
    }
    names
}
