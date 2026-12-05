//! Names to de Bruijn indices: an `Ast` becomes a kernel `Program`. A name is the innermost
//! lambda parameter or definition of that name, else the environment's; every application,
//! projection, label lookup, ascription, label, lambda and given is wrapped in a place whose
//! span is kept. The inputs are the program's free variables, the first written outermost.
//! The type of a given is a closed program: it may use the definitions above it, which it
//! carries along, and no lambda parameter. It is evaluated here: a record type gives an input
//! per label, shared by every `given` of that label, and the given is the record of them. A
//! `use` is the host's value of the module. Knows the AST, the kernel's programs and the host.
//! Over 300 lines: one walk over the syntax tree, a case per construct.

use std::sync::Arc;

use crate::{
    host::{Host, ModuleError},
    kernel::{
        Boxed, Named, Place, Program, Term, alternatives, anything, boxed, evaluate, field, hole,
        knob, named, nothing, number, same, text, tuple, unit, univ,
    },
};

use super::{
    Environment, Given, SyntaxError,
    grammar::{Ast, Setting, Span, written_labels},
};

/// A name in scope.
#[derive(Clone, Copy)]
enum Binder<'a, 's> {
    Parameter(&'s str),
    /// A definition and the value written for it.
    Definition(&'s str, &'a Ast<'s>),
    /// In the type of a given: a name it may not use.
    Hidden(&'s str),
    /// In the type of a given: a definition whose own value has errors, reported where it is
    /// defined, so not again where it is used.
    Broken(&'s str),
}

impl<'s> Binder<'_, 's> {
    fn name(&self) -> &'s str {
        match self {
            Binder::Parameter(name)
            | Binder::Definition(name, _)
            | Binder::Hidden(name)
            | Binder::Broken(name) => name,
        }
    }
}

/// A definition as the type of a given sees it.
enum Closed {
    Program(Program),
    /// It uses a parameter or is a given.
    Open,
    /// Its own value has errors.
    Broken,
}

/// What resolving gave: the program, its givens and places, and the errors.
pub struct Resolved {
    pub program: Program,
    pub givens: Vec<Given>,
    pub places: Vec<Span>,
    pub holes: Vec<Place>,
    pub errors: Vec<SyntaxError>,
}

/// Resolves with the count of `given`s as the count of inputs, and again with the count found
/// when givens share labels.
pub fn resolve(ast: &Ast, environment: &Environment, host: Option<&Host>) -> Resolved {
    let guess = count_givens(ast);
    let first = resolve_with(ast, environment, host, guess);
    match first.givens.len() == guess {
        true => first,
        false => resolve_with(ast, environment, host, first.givens.len()),
    }
}

fn resolve_with(
    ast: &Ast,
    environment: &Environment,
    host: Option<&Host>,
    all_givens: usize,
) -> Resolved {
    let mut resolver = Resolver {
        environment,
        host,
        scope: Vec::new(),
        places: Vec::new(),
        holes: Vec::new(),
        givens: Vec::new(),
        all_givens,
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
    host: Option<&'a Host>,
    scope: Vec<Binder<'a, 's>>,
    places: Vec<Span>,
    holes: Vec<Place>,
    givens: Vec<Given>,
    /// The inputs of the whole program, known before resolving.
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
            Ast::Use(name, span, native) => self.used(name, span, *native),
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
                let value = match &statement.value {
                    Ast::Given(type_of, span) if written_labels(type_of).is_none() => {
                        Arc::new(self.named_given(statement.name, type_of, span))
                    }
                    _ => Arc::new(self.resolve(&statement.value)),
                };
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
                Binder::Broken(broken) if *broken == name => {
                    return Program::Constant(nothing());
                }
                Binder::Hidden(_) | Binder::Broken(_) => {}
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
                provided_by: self.host.and_then(|host| host.provider_of(name)),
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

    /// The value of the module `name` from the host, or of its native side.
    fn used(&mut self, name: &str, span: &Span, native: bool) -> Program {
        let known = Vec::new;
        let Some(host) = self.host else {
            return self.error(SyntaxError::UnknownModule {
                name: name.into(),
                span: span.clone(),
                known: known(),
            });
        };
        let value = match native {
            true => host.native_side(name),
            false => host.module(name),
        };
        match value {
            Ok(value) => Program::Constant(value),
            Err(ModuleError::Unknown { known, .. }) => self.error(SyntaxError::UnknownModule {
                name: name.into(),
                span: span.clone(),
                known,
            }),
            Err(error) => self.error(SyntaxError::Module {
                name: name.into(),
                span: span.clone(),
                error: Box::new(error),
            }),
        }
    }

    /// A definition `name = given T;` where `T` is not a record of labelled fields written out:
    /// one input labelled by `name`.
    fn named_given(&mut self, name: &str, type_of: &'a Ast<'s>, span: &Span) -> Program {
        if self.in_given_type {
            return self.error(SyntaxError::GivenInGivenType { span: span.clone() });
        }
        let errors = self.errors.len();
        let type_program = self.given_type(type_of);
        let position = if self.errors.len() == errors
            && let Ok(content) = evaluate(&type_program, &[])
        {
            self.labelled_input(name, content, span)
        } else {
            let position = self.givens.len();
            self.givens.push(Given {
                label: Some(name.to_owned()),
                type_of: type_program,
                span: span.clone(),
            });
            position
        };
        let input = Program::Variable(self.input_index(position));
        self.at(span, input)
    }

    /// A given: of a record type, the record of the inputs of its labels; else the next input
    /// of its own. Its type is resolved on its own.
    fn given(&mut self, type_of: &'a Ast<'s>, span: &Span) -> Program {
        if self.in_given_type {
            return self.error(SyntaxError::GivenInGivenType { span: span.clone() });
        }
        let errors = self.errors.len();
        let type_program = self.given_type(type_of);
        let fields = (self.errors.len() == errors)
            .then(|| evaluate(&type_program, &[]).ok())
            .flatten()
            .and_then(|type_term| record_fields(&type_term));
        let Some(fields) = fields else {
            let position = self.givens.len();
            self.givens.push(Given {
                label: None,
                type_of: type_program,
                span: span.clone(),
            });
            let input = Program::Variable(self.input_index(position));
            return self.at(span, input);
        };
        let parts = fields
            .into_iter()
            .map(|(label, content)| {
                let position = self.labelled_input(&label, content, span);
                Program::Field {
                    name: label.as_str().into(),
                    content: Arc::new(Program::Variable(self.input_index(position))),
                    unlevelled: 0,
                }
            })
            .collect();
        self.at(span, Program::Tuple(parts))
    }

    /// The input of `label`: the one of an earlier given, which must have the same type, or a
    /// new one.
    fn labelled_input(&mut self, label: &str, content: Term, span: &Span) -> usize {
        let earlier = self
            .givens
            .iter()
            .position(|g| g.label.as_deref() == Some(label));
        let Some(position) = earlier else {
            self.givens.push(Given {
                label: Some(label.to_owned()),
                type_of: Program::Constant(content),
                span: span.clone(),
            });
            return self.givens.len() - 1;
        };
        let first = &self.givens[position];
        let agrees = matches!(&first.type_of, Program::Constant(t) if same(t, &content));
        if !agrees {
            self.errors.push(SyntaxError::GivenConflict {
                label: label.to_owned(),
                span: span.clone(),
                first: first.span.clone(),
            });
        }
        position
    }

    /// The de Bruijn index of input `position` here: inputs are outside every binder, the
    /// first outermost. Wraps when the count of inputs is a guess that is too small; such a
    /// program is resolved again.
    fn input_index(&self, position: usize) -> usize {
        (self.scope.len() + self.all_givens).wrapping_sub(1 + position)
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
                Binder::Parameter(_) | Binder::Hidden(_) | Binder::Broken(_) => Closed::Open,
            };
            match usable {
                Closed::Program(program) => {
                    values.push(program);
                    self.scope.push(*binder);
                }
                Closed::Open => self.scope.push(Binder::Hidden(binder.name())),
                Closed::Broken => self.scope.push(Binder::Broken(binder.name())),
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

    /// `value` resolved in the current scope: a program when that gives no error, open when it
    /// uses a parameter, else broken.
    fn closed(&mut self, value: &'a Ast<'s>) -> Closed {
        let errors = self.errors.len();
        let program = self.resolve(value);
        let found: Vec<SyntaxError> = self.errors.drain(errors..).collect();
        if found.is_empty() {
            return Closed::Program(program);
        }
        let open = found.iter().all(|e| {
            matches!(
                e,
                SyntaxError::GivenTypeUsesParameter { .. } | SyntaxError::GivenInGivenType { .. }
            )
        });
        if open { Closed::Open } else { Closed::Broken }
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
        | Ast::Use(..)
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

/// The labels of a record type and the type of each, in order: the boxes of its one
/// alternative, each a label followed by its content.
fn record_fields(type_of: &Term) -> Option<Vec<(String, Term)>> {
    let words = alternatives(type_of);
    let [word] = words.as_slice() else {
        return None;
    };
    if word.is_empty() {
        return None;
    }
    word.iter()
        .map(|atom| {
            let (Boxed, content) = atom.get::<Boxed>()?;
            let (label, rest) = content.split_first()?;
            let (Named { name, .. }, ()) = label.get::<Named>()?;
            Some((name.to_string(), tuple(rest).ok()?))
        })
        .collect()
}
