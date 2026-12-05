//! Where the parts of a file are written, from its syntax tree alone: what an editor rewrites
//! and shows. Each `use`, each definition (its name, value and whole statement), each argument
//! of an application, each knob, each hole, the `provide`; a function's parameters and its
//! inside. `uses_of` finds every use a definition's name reaches. Neither resolves names or
//! checks, so both work on a file that does not check; on a file that does not parse they see
//! what the grammar's recovery keeps (`grammar::file_grammar`). Knows the syntax tree and the
//! tokens; nothing of programs. Over 300 lines: one walk over the syntax tree for the outline
//! and one for the uses share the spans' arithmetic.

use chumsky::prelude::*;

use super::{
    SyntaxError,
    grammar::{self, Ast, Setting, Span, Statement},
    input,
    lex::{self, Token},
    syntax_errors,
};

/// The outline of a file. `errors` are its grammar's errors; what they skipped is not in it.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Outline {
    pub uses: Vec<OutlineUse>,
    pub definitions: Vec<OutlineDefinition>,
    pub provided: Option<OutlineProvide>,
    pub holes: Vec<Span>,
    pub knobs: Vec<OutlineKnob>,
    pub errors: Vec<SyntaxError>,
}

/// `use name;`, or `native use name;`.
#[derive(Debug, Clone, PartialEq)]
pub struct OutlineUse {
    pub name: String,
    /// Whether it is the module's native side that is used.
    pub native: bool,
    pub name_span: Span,
    pub statement_span: Span,
}

/// `name = value;`: the name, the value and the statement from the name to its semicolon. A
/// label of `open t;` is a definition `l = t.l` whose statement is the `open`'s.
#[derive(Debug, Clone, PartialEq)]
pub struct OutlineDefinition {
    pub name: String,
    pub name_span: Span,
    pub statement_span: Span,
    pub value: OutlineValue,
    /// Whether the definition is a label of an `open`.
    pub opened: bool,
}

/// `provide value;`, the whole statement and its value.
#[derive(Debug, Clone, PartialEq)]
pub struct OutlineProvide {
    pub statement_span: Span,
    pub value: OutlineValue,
}

/// A value as written: its span; the application it is, when it is one application of a name
/// or a module's member; the function it is, when it is one; the names it reads that it does
/// not bind itself, in order, once each; the knobs in it.
#[derive(Debug, Clone, PartialEq)]
pub struct OutlineValue {
    pub span: Span,
    pub call: Option<Call>,
    pub function: Option<OutlineFunction>,
    pub reads: Vec<String>,
    pub knobs: Vec<OutlineKnob>,
}

/// A name, or a module's member `m.f`, applied to arguments written one after another.
#[derive(Debug, Clone, PartialEq)]
pub struct Call {
    /// The name of what is applied: as written (`clamp`, `sdf.box`), or the environment's name
    /// of an operator (`add` for `+`).
    pub head: String,
    pub head_span: Span,
    /// An operator as written (`+`); none for a name applied.
    pub symbol: Option<String>,
    /// Where the program places the application: from the head to the last argument, or the
    /// operator alone.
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
    Knob(OutlineKnob),
    Number(f64),
    Hole,
    /// Anything larger.
    Expression,
}

/// `knob 0.3 (max: 1.0)`: its value, the span of the number, and the settings as written.
#[derive(Debug, Clone, PartialEq)]
pub struct OutlineKnob {
    pub value: f64,
    pub span: Span,
    pub settings: Vec<(String, Setting)>,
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
        errors: syntax_errors(errors),
        ..Outline::default()
    };
    let Some(file) = file else {
        return outline;
    };
    let writer = Writer { source };
    for statement in &file.statements {
        match &statement.value {
            Ast::Use(name, span, native) => outline.uses.push(OutlineUse {
                name: (*name).to_owned(),
                native: *native,
                name_span: span.clone(),
                statement_span: statement.whole.clone(),
            }),
            _ => outline.definitions.push(writer.definition(statement)),
        }
        collect_leaves(&statement.value, &mut outline.holes, &mut outline.knobs);
    }
    if let Some(provided) = &file.provided {
        outline.provided = Some(OutlineProvide {
            statement_span: provided.whole.clone(),
            value: writer.value(&provided.term, provided.span.clone()),
        });
        collect_leaves(&provided.term, &mut outline.holes, &mut outline.knobs);
    }
    outline
}

/// Builds the outline's parts; knows the source for spans the tree does not keep.
struct Writer<'a> {
    source: &'a str,
}

impl Writer<'_> {
    fn definition(&self, statement: &Statement) -> OutlineDefinition {
        OutlineDefinition {
            name: statement.name.to_owned(),
            name_span: statement.span.clone(),
            statement_span: statement.whole.clone(),
            value: self.value(&statement.value, statement.value_span.clone()),
            opened: statement.opened,
        }
    }

    fn value(&self, ast: &Ast, span: Span) -> OutlineValue {
        let mut knobs = Vec::new();
        collect_leaves(ast, &mut Vec::new(), &mut knobs);
        let mut reads = Vec::new();
        free_names(ast, &mut Vec::new(), &mut reads);
        OutlineValue {
            call: self.call(ast, &span),
            function: self.function(ast, &span),
            reads,
            knobs,
            span,
        }
    }

    /// The call `ast`, written at `span`, is: a name or `m.f` applied to arguments one after
    /// another, or an operator on its operands. An argument's span runs from the end of what is
    /// before it to the end of its application, trimmed.
    fn call(&self, ast: &Ast, span: &Span) -> Option<Call> {
        if let Ast::Operator(name, at, operands) = ast {
            return self.operation(name, at, operands, span);
        }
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
            Ast::Get(inside, _, None, span) if matches!(**inside, Ast::Name(..)) => span.clone(),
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
            symbol: None,
            arguments,
        })
    }

    /// The call an operator `name`, written at `at` inside `span`, is: its operands are what is
    /// written before and after it, or after it alone, inside the brackets around all of it.
    fn operation(&self, name: &str, at: &Span, operands: &[Ast], span: &Span) -> Option<Call> {
        let inside = self.unbracketed(span.clone());
        let spans = match operands.len() {
            1 => vec![self.trimmed(at.end..inside.end)],
            2 => vec![
                self.trimmed(inside.start..at.start),
                self.trimmed(at.end..inside.end),
            ],
            _ => return None,
        };
        let arguments = operands.iter().zip(spans);
        Some(Call {
            head: name.to_owned(),
            head_span: at.clone(),
            symbol: Some(self.source[at.clone()].to_owned()),
            span: at.clone(),
            arguments: arguments
                .map(|(operand, span)| self.argument(operand, span))
                .collect(),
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
        let mut lambda_span = span.clone();
        while let Ast::Lambda {
            parameter,
            domain,
            body: inside,
            span,
        } = body
        {
            parameters.push(OutlineParameter {
                name: (*parameter).to_owned(),
                domain: domain.as_deref().and_then(|d| self.domain_span(d, span)),
            });
            lambda_span = span.clone();
            body = inside;
        }
        if parameters.is_empty() {
            return None;
        }
        let mut definitions = Vec::new();
        let mut result_start = self.after_fat_arrow(&lambda_span);
        while let Ast::Define(statement, rest) = body {
            definitions.push(self.definition(statement));
            result_start = statement.whole.end;
            body = rest;
        }
        // Definitions before the result are a block in brackets: the result ends inside them.
        let body_span = self.after_fat_arrow(&lambda_span)..lambda_span.end;
        let result_end = match definitions.is_empty() {
            true => lambda_span.end,
            false => self.unbracketed(body_span).end,
        };
        let result_span = self.trimmed(result_start..result_end);
        Some(OutlineFunction {
            parameters,
            definitions,
            result: Box::new(self.value(body, result_span)),
        })
    }

    /// The span of a lambda's domain: between its `::` and the `)` closing its binder.
    fn domain_span(&self, _domain: &Ast, lambda: &Span) -> Option<Span> {
        let tokens = self.tokens(lambda);
        let colons = tokens.iter().position(|(t, _)| *t == Token::DoubleColon)?;
        let mut depth = 0usize;
        for (token, span) in &tokens[colons + 1..] {
            match token {
                Token::Open => depth += 1,
                Token::Close if depth == 0 => {
                    return Some(self.trimmed(tokens[colons].1.end..span.start));
                }
                Token::Close => depth -= 1,
                _ => {}
            }
        }
        None
    }

    /// Where the body of the lambda written at `lambda` starts: after its first `=>` outside
    /// parentheses.
    fn after_fat_arrow(&self, lambda: &Span) -> usize {
        let mut depth = 0usize;
        for (token, span) in self.tokens(lambda) {
            match token {
                Token::Open => depth += 1,
                Token::Close => depth = depth.saturating_sub(1),
                Token::FatArrow if depth == 0 => return span.end,
                _ => {}
            }
        }
        lambda.start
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
            call: self.call(ast, &span).map(Box::new),
            fields: self.fields(ast),
            reads,
            span,
        }
    }

    /// The fields of a record written out, each content as an argument written after its
    /// colon.
    fn fields(&self, ast: &Ast) -> Vec<(String, Argument)> {
        let parts = match ast {
            Ast::Tuple(parts) => parts.iter().collect(),
            Ast::Field(..) => vec![ast],
            _ => return Vec::new(),
        };
        let mut fields = Vec::new();
        for part in parts {
            let Ast::Field(label, content, span) = part else {
                return Vec::new();
            };
            let after_label = span.start + label.len();
            let colon = self.source[after_label..span.end]
                .find(':')
                .map_or(after_label, |at| after_label + at + 1);
            let content_span = self.trimmed(colon..span.end);
            fields.push(((*label).to_owned(), self.argument(content, content_span)));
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
        Ast::Knob {
            value,
            span,
            settings,
        } => ArgumentForm::Knob(knob(*value, span, settings)),
        Ast::Number(x) => ArgumentForm::Number(*x),
        Ast::Hole(_) => ArgumentForm::Hole,
        _ => ArgumentForm::Expression,
    }
}

fn knob(value: f64, span: &Span, settings: &[(&str, Setting)]) -> OutlineKnob {
    OutlineKnob {
        value,
        span: span.clone(),
        settings: settings
            .iter()
            .map(|(name, setting)| ((*name).to_owned(), setting.clone()))
            .collect(),
    }
}

/// The parts of `ast`, each once.
fn children<'a, 's>(ast: &'a Ast<'s>) -> Vec<&'a Ast<'s>> {
    match ast {
        Ast::Number(_)
        | Ast::Text(_)
        | Ast::Name(..)
        | Ast::Bare(_)
        | Ast::Nothing
        | Ast::Unit
        | Ast::Boxed(None)
        | Ast::Universe(_)
        | Ast::Use(..)
        | Ast::Hole(_)
        | Ast::Knob { .. } => Vec::new(),
        Ast::Boxed(Some(a))
        | Ast::Lift(a)
        | Ast::Given(a, _)
        | Ast::Project(a, _, _)
        | Ast::Get(a, _, _, _)
        | Ast::Field(_, a, _) => vec![a],
        Ast::Lambda { domain, body, .. } => domain.iter().map(|d| &**d).chain([&**body]).collect(),
        Ast::Arrow {
            domain, codomain, ..
        } => vec![domain, codomain],
        Ast::Apply(a, b, _) | Ast::Ascribe(a, b, _) => vec![a, b],
        Ast::Operator(_, _, parts) | Ast::Tuple(parts) | Ast::Sum(parts) => parts.iter().collect(),
        Ast::Define(statement, body) => vec![&statement.value, body],
    }
}

/// Every hole and knob in `ast`, in order.
fn collect_leaves(ast: &Ast, holes: &mut Vec<Span>, knobs: &mut Vec<OutlineKnob>) {
    match ast {
        Ast::Hole(span) => holes.push(span.clone()),
        Ast::Knob {
            value,
            span,
            settings,
        } => knobs.push(knob(*value, span, settings)),
        _ => children(ast)
            .into_iter()
            .for_each(|c| collect_leaves(c, holes, knobs)),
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
            under(parameter.unwrap_or(""), codomain, bound, into);
        }
        Ast::Define(statement, body) => {
            free_names(&statement.value, bound, into);
            under(statement.name, body, bound, into);
        }
        _ => children(ast)
            .into_iter()
            .for_each(|c| free_names(c, bound, into)),
    }
}

/// Where the top-level definition `name` is written, its name, and every use it reaches, in
/// order: not a parameter, an inner definition or a later definition of the same name, nor a
/// label or a lookup after a dot. Empty when no top-level definition has that name. Works on
/// what the grammar's recovery keeps of a file that does not parse.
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
            reached(&statement.value, name, &mut uses);
            if statement.name == name {
                return uses;
            }
        } else if statement.name == name && !matches!(statement.value, Ast::Use(..)) {
            found = true;
            uses.push(statement.span.clone());
        }
    }
    if let (true, Some(provided)) = (found, &file.provided) {
        reached(&provided.term, name, &mut uses);
    }
    uses
}

/// The uses of `name` in `ast` that are not hidden by a binder of the same name inside it.
fn reached(ast: &Ast, name: &str, into: &mut Vec<Span>) {
    match ast {
        Ast::Name(found, span) if *found == name => into.push(span.clone()),
        Ast::Lambda {
            parameter,
            domain,
            body,
            ..
        } => {
            if let Some(domain) = domain {
                reached(domain, name, into);
            }
            if *parameter != name {
                reached(body, name, into);
            }
        }
        Ast::Arrow {
            parameter,
            domain,
            codomain,
            ..
        } => {
            reached(domain, name, into);
            if *parameter != Some(name) {
                reached(codomain, name, into);
            }
        }
        Ast::Define(statement, body) => {
            reached(&statement.value, name, into);
            if statement.name != name {
                reached(body, name, into);
            }
        }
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
        let after_dot = position > 0 && tokens[position - 1].0 == Token::Dot;
        let label = tokens.get(position + 1).map(|(t, _)| t) == Some(&Token::Colon);
        if !after_dot && !label {
            names.push(((*name).to_owned(), at.clone()));
        }
    }
    names
}
