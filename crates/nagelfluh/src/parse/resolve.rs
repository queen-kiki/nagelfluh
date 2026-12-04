//! Names to de Bruijn indices: an `Ast` becomes a kernel `Program`. A name is the innermost
//! lambda parameter or definition of that name, else the environment's; every application,
//! projection, label lookup, ascription, label, lambda and given is wrapped in a place whose
//! span is kept. The givens are the program's free variables, the first written outermost.
//! The type of a given is a closed program: it may use the definitions above it, which it
//! carries along, and no lambda parameter. Knows the AST and the kernel's programs. Over 300
//! lines: one walk over the syntax tree, a case per construct.

use std::sync::Arc;

use crate::kernel::{
    Place, Program, Term, anything, boxed, field, hole, knob, named, nothing, number, text, tuple,
    unit, univ,
};

use super::{
    Environment, Given, SyntaxError,
    grammar::{Ast, Setting, Span},
};

/// A name in scope.
#[derive(Clone, Copy)]
enum Binder<'a, 's> {
    Parameter(&'s str),
    /// A definition and the value written for it.
    Definition(&'s str, &'a Ast<'s>),
    /// In the type of a given: a name it may not use.
    Hidden(&'s str),
}

impl<'s> Binder<'_, 's> {
    fn name(&self) -> &'s str {
        match self {
            Binder::Parameter(name) | Binder::Definition(name, _) | Binder::Hidden(name) => name,
        }
    }
}

/// What resolving gave: the program, its givens and places, and the errors.
pub struct Resolved {
    pub program: Program,
    pub givens: Vec<Given>,
    pub places: Vec<Span>,
    pub holes: Vec<Place>,
    pub errors: Vec<SyntaxError>,
}

pub fn resolve(ast: &Ast, environment: &Environment) -> Resolved {
    let mut resolver = Resolver {
        environment,
        scope: Vec::new(),
        places: Vec::new(),
        holes: Vec::new(),
        givens: Vec::new(),
        all_givens: count_givens(ast),
        in_given_type: false,
        errors: Vec::new(),
    };
    let program = resolver.resolve(ast);
    Resolved {
        program,
        givens: resolver.givens,
        places: resolver.places,
        holes: resolver.holes,
        errors: resolver.errors,
    }
}

struct Resolver<'a, 's> {
    environment: &'a Environment,
    scope: Vec<Binder<'a, 's>>,
    places: Vec<Span>,
    holes: Vec<Place>,
    givens: Vec<Given>,
    /// The givens of the whole program, counted before resolving.
    all_givens: usize,
    in_given_type: bool,
    errors: Vec<SyntaxError>,
}

impl<'a, 's> Resolver<'a, 's> {
    fn resolve(&mut self, ast: &'a Ast<'s>) -> Program {
        let constant = Program::Constant;
        match ast {
            Ast::Number(x) => constant(number(*x, 0)),
            Ast::Text(t) => constant(text(t, 0)),
            Ast::Name(name, span) => self.name(name, span),
            Ast::Bare(name) => constant(named(name, 0)),
            Ast::Nothing => constant(nothing()),
            Ast::Unit => constant(unit()),
            Ast::Boxed(None) => constant(boxed(&unit()).expect("the empty box is one alternative")),
            Ast::Boxed(Some(inside)) => Program::Boxed(self.arc(inside)),
            Ast::Universe(index) => constant(univ(*index)),
            Ast::Lift(inside) => Program::Lift(self.arc(inside)),
            Ast::Given(type_of, span) => self.given(type_of, span),
            Ast::Hole(span) => {
                let place =
                    Place(u32::try_from(self.places.len()).expect("fewer places than characters"));
                self.holes.push(place);
                self.at(span, Program::Constant(hole(place)))
            }
            Ast::Knob {
                value,
                span,
                settings,
            } => self.knob(*value, span, settings),
            Ast::Lambda {
                parameter,
                domain,
                body,
                span,
            } => {
                let domain = match domain {
                    Some(domain) => self.resolve(domain),
                    None => constant(anything()),
                };
                let body = self.under(Binder::Parameter(parameter), body);
                self.at(span, Program::lambda(domain, body))
            }
            Ast::Arrow {
                parameter,
                domain,
                codomain,
                span,
            } => {
                let domain = Program::Lift(self.arc(domain));
                let codomain = self.under(Binder::Parameter(parameter.unwrap_or("")), codomain);
                self.at(span, Program::lambda(domain, codomain))
            }
            Ast::Apply(function, argument, span) => {
                let applied = Program::apply(self.resolve(function), self.resolve(argument));
                self.at(span, applied)
            }
            Ast::Operator(name, span, operands) => self.operator(name, span, operands),
            Ast::Project(inside, position, span) => {
                let projected = Program::Project(self.arc(inside), *position);
                self.at(span, projected)
            }
            Ast::Get(inside, label, None, span) => {
                let looked = Program::Get(self.arc(inside), (*label).into());
                self.at(span, looked)
            }
            Ast::Get(inside, label, Some(level), span) => {
                let looked = Program::GetAt(self.arc(inside), (*label).into(), *level);
                self.at(span, looked)
            }
            Ast::Field(label, content, span) => {
                let field = Program::Field {
                    name: (*label).into(),
                    content: self.arc(content),
                    unlevelled: 0,
                };
                self.at(span, field)
            }
            Ast::Tuple(parts) => Program::Tuple(parts.iter().map(|p| self.resolve(p)).collect()),
            Ast::Sum(parts) => Program::Sum(parts.iter().map(|p| self.resolve(p)).collect()),
            Ast::Ascribe(term, type_of, span) => {
                let ascribed = Program::Ascribe {
                    term: self.arc(term),
                    type_of: self.arc(type_of),
                };
                self.at(span, ascribed)
            }
            Ast::Define(statement, body) => {
                let value = Arc::new(self.resolve(&statement.value));
                let binder = Binder::Definition(statement.name, &statement.value);
                let body = Arc::new(self.under(binder, body));
                Program::Define { value, body }
            }
        }
    }

    fn arc(&mut self, ast: &'a Ast<'s>) -> Arc<Program> {
        Arc::new(self.resolve(ast))
    }

    /// `ast` with `binder` in scope.
    fn under(&mut self, binder: Binder<'a, 's>, ast: &'a Ast<'s>) -> Program {
        self.scope.push(binder);
        let program = self.resolve(ast);
        self.scope.pop();
        program
    }

    /// `program` at a new place written at `span`.
    fn at(&mut self, span: &Span, program: Program) -> Program {
        let place = u32::try_from(self.places.len()).expect("fewer places than characters");
        self.places.push(span.clone());
        Program::at(place, program)
    }

    /// A name: a binder by its de Bruijn index among the binders not hidden, else the
    /// environment's value.
    fn name(&mut self, name: &str, span: &Span) -> Program {
        let mut index = 0;
        for binder in self.scope.iter().rev() {
            match binder {
                Binder::Hidden(hidden) if *hidden == name => {
                    return self.error(SyntaxError::GivenTypeUsesParameter {
                        name: name.into(),
                        span: span.clone(),
                    });
                }
                Binder::Hidden(_) => {}
                found if found.name() == name => return Program::Variable(index),
                _ => index += 1,
            }
        }
        self.environment_value(name, span)
    }

    fn environment_value(&mut self, name: &str, span: &Span) -> Program {
        match self.environment.get(name) {
            Some(value) => Program::Constant(value.clone()),
            None => self.error(SyntaxError::Unbound {
                name: name.into(),
                span: span.clone(),
            }),
        }
    }

    /// Records `error`; the program goes on with `!` in its place.
    fn error(&mut self, error: SyntaxError) -> Program {
        self.errors.push(error);
        Program::Constant(nothing())
    }

    /// The environment's `name` applied to the operands one at a time.
    fn operator(&mut self, name: &str, span: &Span, operands: &'a [Ast<'s>]) -> Program {
        let function = self.environment_value(name, span);
        let applied = operands
            .iter()
            .fold(function, |f, o| Program::apply(f, self.resolve(o)));
        self.at(span, applied)
    }

    /// A knob: an atom of its own, its settings a record of literals.
    fn knob(&mut self, value: f64, span: &Span, settings: &[(&str, Setting)]) -> Program {
        let fields: Result<Vec<Term>, _> = settings
            .iter()
            .map(|(name, setting)| {
                let literal = match setting {
                    Setting::Number(x) => number(*x, 0),
                    Setting::Text(t) => text(t, 0),
                };
                field(name, 0, &literal)
            })
            .collect();
        match fields.and_then(|fields| tuple(&fields)) {
            Ok(record) => Program::Constant(knob(span.clone(), value, record)),
            Err(error) => self.error(SyntaxError::Invalid {
                span: span.clone(),
                message: error.to_string(),
            }),
        }
    }

    /// A given: the next free variable outside every binder, its type resolved on its own.
    fn given(&mut self, type_of: &'a Ast<'s>, span: &Span) -> Program {
        if self.in_given_type {
            return self.error(SyntaxError::GivenInGivenType { span: span.clone() });
        }
        let type_program = self.given_type(type_of);
        let position = self.givens.len();
        self.givens.push(Given {
            type_of: type_program,
            span: span.clone(),
        });
        let index = self.scope.len() + self.all_givens - 1 - position;
        self.at(span, Program::Variable(index))
    }

    /// The type of a given as a closed program: the definitions in scope that use no
    /// parameter and no given, each resolved again around it, the rest hidden.
    fn given_type(&mut self, type_of: &'a Ast<'s>) -> Program {
        let outer = std::mem::take(&mut self.scope);
        self.in_given_type = true;
        let mut values = Vec::new();
        for binder in &outer {
            let usable = match binder {
                Binder::Definition(_, value) => self.closed(value),
                Binder::Parameter(_) | Binder::Hidden(_) => None,
            };
            match usable {
                Some(program) => {
                    values.push(program);
                    self.scope.push(*binder);
                }
                None => self.scope.push(Binder::Hidden(binder.name())),
            }
        }
        let body = self.resolve(type_of);
        self.in_given_type = false;
        self.scope = outer;
        values
            .into_iter()
            .rev()
            .fold(body, |body, value| Program::Define {
                value: Arc::new(value),
                body: Arc::new(body),
            })
    }

    /// `value` resolved in the current scope, when that gives no error.
    fn closed(&mut self, value: &'a Ast<'s>) -> Option<Program> {
        let errors = self.errors.len();
        let program = self.resolve(value);
        let clean = self.errors.len() == errors;
        self.errors.truncate(errors);
        clean.then_some(program)
    }
}

/// The givens written in `ast`, outside the types of givens.
fn count_givens(ast: &Ast) -> usize {
    let count = |parts: &[&Ast]| parts.iter().map(|a| count_givens(a)).sum::<usize>();
    match ast {
        Ast::Number(_)
        | Ast::Text(_)
        | Ast::Name(..)
        | Ast::Bare(_)
        | Ast::Nothing
        | Ast::Unit
        | Ast::Boxed(None)
        | Ast::Universe(_)
        | Ast::Knob { .. }
        | Ast::Hole(_) => 0,
        Ast::Given(..) => 1,
        Ast::Boxed(Some(a))
        | Ast::Lift(a)
        | Ast::Project(a, _, _)
        | Ast::Get(a, _, _, _)
        | Ast::Field(_, a, _) => count_givens(a),
        Ast::Lambda { domain, body, .. } => {
            domain.as_deref().map_or(0, count_givens) + count_givens(body)
        }
        Ast::Arrow {
            domain, codomain, ..
        } => count(&[domain, codomain]),
        Ast::Apply(a, b, _) | Ast::Ascribe(a, b, _) => count(&[a, b]),
        Ast::Operator(_, _, parts) | Ast::Tuple(parts) | Ast::Sum(parts) => {
            parts.iter().map(count_givens).sum()
        }
        Ast::Define(statement, body) => count(&[&statement.value, body]),
    }
}
