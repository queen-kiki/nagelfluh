//! A program's givens as the parameter of a function, so that a file and a lambda are resolved
//! alike: `statements; provide e`, where the statements write `given`s, is
//! `(‹givens› :: (l0: T0, ..)) => (statements; e)`, each given read from the parameter by its
//! label. `x = given T` is labelled `x`; `given (a: A, b: B)` gives one field per label and is
//! the record of them, wherever it is written. Givens of one label share their field and are
//! written with one type. A given's type is the domain, outside the function: it sees the
//! modules the program uses, which come from outside it, and the environment, not the
//! definitions. Knows the syntax tree; nothing of programs.

use nagelfluh_core::deep;

use super::{
    SyntaxError,
    format::written,
    grammar::{Ast, Span, Statement, definitions, written_labels},
};

/// The parameter's name. No source text can write it.
pub const GIVENS: &str = "‹givens›";

/// Wide enough that a type is written on one line, for comparing types as written.
const ONE_LINE: usize = usize::MAX / 2;

/// The field of a label: its type and where it is first written.
pub struct Field<'s> {
    pub label: &'s str,
    pub type_of: Ast<'s>,
    pub span: Span,
}

/// `statements` and the `provided` term as one term: a function of the record of its givens
/// when it has any. With the fields of the givens, in order, and the errors.
pub fn as_function<'s>(
    statements: Vec<Statement<'s>>,
    provided: Ast<'s>,
) -> (Ast<'s>, Vec<Field<'s>>, Vec<SyntaxError>) {
    let uses: Vec<(&'s str, Ast<'s>)> = statements
        .iter()
        .filter(|statement| matches!(statement.value, Ast::Use(..)))
        .map(|statement| (statement.name, statement.value.clone()))
        .collect();
    let mut body = definitions(statements, provided);
    let mut quotient = Quotient::default();
    quotient.rewrite(&mut body);
    let Some(first) = quotient.fields.first() else {
        return (body, quotient.fields, quotient.errors);
    };
    let span = first.span.clone();
    let field = |field: &Field<'s>| {
        let mut type_of = field.type_of.clone();
        with_modules(&mut type_of, &uses, &mut Vec::new());
        Ast::Field(field.label, Box::new(type_of), field.span.clone(), false)
    };
    let domain = Ast::Tuple(quotient.fields.iter().map(field).collect(), true);
    let function = Ast::Lambda {
        parameter: GIVENS,
        domain: Some(Box::new(domain)),
        body: Box::new(body),
        span: span.clone(),
        arrow: false,
        domain_span: Some(span),
    };
    (function, quotient.fields, quotient.errors)
}

/// Each name in `ast` that a `use` statement binds, and nothing in `ast` binds again, as the
/// module itself.
fn with_modules<'s>(ast: &mut Ast<'s>, uses: &[(&'s str, Ast<'s>)], bound: &mut Vec<&'s str>) {
    deep(|| match ast {
        Ast::Name(name, _) if !bound.contains(name) => {
            if let Some((_, module)) = uses.iter().find(|(used, _)| used == name) {
                *ast = module.clone();
            }
        }
        Ast::Mu(name, inside, _) => {
            bound.push(name);
            with_modules(inside, uses, bound);
            bound.pop();
        }
        Ast::Lambda {
            parameter,
            domain,
            body,
            ..
        } => {
            if let Some(domain) = domain {
                with_modules(domain, uses, bound);
            }
            bound.push(parameter);
            with_modules(body, uses, bound);
            bound.pop();
        }
        Ast::Define(statement, body) => {
            with_modules(&mut statement.value, uses, bound);
            bound.push(statement.name);
            with_modules(body, uses, bound);
            bound.pop();
        }
        other => parts(other)
            .into_iter()
            .for_each(|part| with_modules(part, uses, bound)),
    })
}

#[derive(Default)]
struct Quotient<'s> {
    fields: Vec<Field<'s>>,
    errors: Vec<SyntaxError>,
}

impl<'s> Quotient<'s> {
    /// Every given in `ast`, outside the types of givens, replaced by what it reads.
    fn rewrite(&mut self, ast: &mut Ast<'s>) {
        deep(|| match ast {
            Ast::Define(statement, body) => {
                match &statement.value {
                    Ast::Given(type_of, span) if written_labels(type_of).is_none() => {
                        let read = self.labelled(statement.name, type_of, span);
                        statement.value = read;
                    }
                    _ => self.rewrite(&mut statement.value),
                }
                self.rewrite(body);
            }
            Ast::Given(type_of, span) => {
                let (type_of, span) = (type_of.as_ref().clone(), span.clone());
                *ast = self.record(&type_of, &span);
            }
            other => parts(other).into_iter().for_each(|part| self.rewrite(part)),
        })
    }

    /// `given (a: A, ..)`: the record of the fields of its labels. A given of another type
    /// written outside a definition has no label.
    fn record(&mut self, type_of: &Ast<'s>, span: &Span) -> Ast<'s> {
        let fields: Vec<(&'s str, &Ast<'s>, Span)> = match type_of {
            Ast::Field(label, inside, at, _) => vec![(*label, inside.as_ref(), at.clone())],
            Ast::Tuple(parts, _) => parts
                .iter()
                .filter_map(|part| match part {
                    Ast::Field(label, inside, at, _) => Some((*label, inside.as_ref(), at.clone())),
                    _ => None,
                })
                .collect(),
            _ => Vec::new(),
        };
        if fields.is_empty() {
            self.errors
                .push(SyntaxError::UnlabelledGiven { span: span.clone() });
            return Ast::Sum(Vec::new());
        }
        let parts = fields
            .into_iter()
            .map(|(label, inside, at)| {
                let read = self.labelled(label, inside, span);
                Ast::Field(label, Box::new(read), at, false)
            })
            .collect();
        Ast::Tuple(parts, true)
    }

    /// The parameter's field `label`, of type `type_of`, given at `span`.
    fn labelled(&mut self, label: &'s str, type_of: &Ast<'s>, span: &Span) -> Ast<'s> {
        match self.fields.iter().find(|field| field.label == label) {
            Some(first) if written(&first.type_of, ONE_LINE) != written(type_of, ONE_LINE) => {
                self.errors.push(SyntaxError::GivenConflict {
                    label: label.to_owned(),
                    span: span.clone(),
                    first: first.span.clone(),
                });
            }
            Some(_) => {}
            None => self.fields.push(Field {
                label,
                type_of: type_of.clone(),
                span: span.clone(),
            }),
        }
        let parameter = Box::new(Ast::Name(GIVENS, span.clone()));
        Ast::Get(parameter, label, span.clone())
    }
}

/// The parts of `ast` that are terms, but not the type of a given.
fn parts<'a, 's>(ast: &'a mut Ast<'s>) -> Vec<&'a mut Ast<'s>> {
    match ast {
        Ast::Number(..)
        | Ast::Text(..)
        | Ast::Name(..)
        | Ast::Levelled(..)
        | Ast::Bare(..)
        | Ast::Use(..)
        | Ast::Given(..) => Vec::new(),
        Ast::Boxed(inside)
        | Ast::Lift(inside)
        | Ast::Lower(inside)
        | Ast::Mu(_, inside, _)
        | Ast::Project(inside, _, _)
        | Ast::Get(inside, _, _)
        | Ast::Field(_, inside, _, _) => vec![inside.as_mut()],
        Ast::Lambda { domain, body, .. } => {
            let domain = domain.as_deref_mut().into_iter();
            domain.chain([body.as_mut()]).collect()
        }
        Ast::Apply(function, argument, _) => vec![function.as_mut(), argument.as_mut()],
        Ast::Operator(_, _, parts) | Ast::Tuple(parts, _) | Ast::Sum(parts) | Ast::Meet(parts) => {
            parts.iter_mut().collect()
        }
        Ast::Define(statement, body) => vec![&mut statement.value, body.as_mut()],
    }
}
