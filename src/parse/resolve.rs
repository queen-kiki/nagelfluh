//! Names to de Bruijn indices: an `Ast` becomes a program of the core. A name is the innermost
//! lambda parameter, recursive type or definition of that name, else the environment's; every
//! application, projection, label lookup, ascription, label, lambda and given is wrapped in a
//! place whose span is kept. `unbox a` and `fold f a` are the formers, not applications.
//!
//! The program's free variables are, outermost first, what it reads from around it and then
//! its inputs. Read from around it are the modules it uses and the values of the environment
//! that are not plain data; plain data is a constant. The type of a given is evaluated here,
//! in the definitions above it that use no parameter and no given: a record type gives an
//! input per label, shared by every `given` of that label, and the given is the record of
//! them. Knows the AST, the core's programs and the host. Over 300 lines: one walk over the
//! syntax tree, a case per construct.

use std::sync::Arc;

use nagelfluh_core::{
    data::{Data, Leaf, Token},
    deep,
    program::{Place, Program, Written},
    run::run,
    value::Value,
};

use crate::host::{Host, ModuleError};

use super::{
    ANY, Environment, FOLD, Given, REPETITION, SyntaxError, UNBOX, core_type,
    format::ascribed_type,
    grammar::{Ast, Span, written_labels},
    key::{self, KEY},
    record,
};

/// A name in scope.
#[derive(Clone, Copy)]
enum Binder<'a, 's> {
    /// The parameter of a lambda, or the name of a recursive type.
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

/// What resolving gave: the program, its givens and places, what it reads from around it, and
/// the errors.
pub struct Resolved {
    pub program: Program,
    pub givens: Vec<Given>,
    pub places: Vec<Span>,
    pub read: Vec<Value>,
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
        givens: Vec::new(),
        read: Vec::new(),
        all_givens,
        in_given_type: false,
        errors: Vec::new(),
    };
    let program = key::sealed(resolver.resolve(ast));
    Resolved {
        program,
        givens: resolver.givens,
        places: resolver.places,
        read: resolver.read.into_iter().map(|(_, value)| value).collect(),
        errors: resolver.errors,
    }
}

struct Resolver<'a, 's> {
    environment: &'a Environment,
    host: Option<&'a Host>,
    scope: Vec<Binder<'a, 's>>,
    places: Vec<Span>,
    givens: Vec<Given>,
    /// What the program reads from around it, each under the name it is read by.
    read: Vec<(String, Value)>,
    /// The inputs of the whole program, known before resolving.
    all_givens: usize,
    in_given_type: bool,
    errors: Vec<SyntaxError>,
}

fn leaf(token: Token, level: i64) -> Program {
    Program::Constant(Data::leaf(&Leaf::new(token, level)))
}

fn nothing() -> Program {
    Program::Constant(Data::nothing())
}

fn moved(by: i64, of: Program) -> Program {
    Program::Moved {
        by,
        of: Arc::new(of),
    }
}

impl<'a, 's> Resolver<'a, 's> {
    /// `ast` as a program: a walk as deep as the tree, so each level through `deep`.
    fn resolve(&mut self, ast: &'a Ast<'s>) -> Program {
        deep(|| self.resolved(ast))
    }

    /// Over 60 lines: one arm per construct of the syntax.
    fn resolved(&mut self, ast: &'a Ast<'s>) -> Program {
        match ast {
            Ast::Number(x, level, _, _) => leaf(Token::number(*x), *level),
            Ast::Text(text, level, _) => leaf(Token::text(text), *level),
            Ast::Name(name, span) => self.name(name, span),
            Ast::Levelled(name, level, span) => match core_type(name, Some(*level)) {
                Some(value) => Program::Constant(value),
                None => self.error(SyntaxError::NoLevels {
                    name: (*name).into(),
                    span: span.clone(),
                }),
            },
            Ast::Bare(name, level) => leaf(Token::name(name), *level),
            Ast::Boxed(inside) => Program::Boxed {
                label: None,
                content: self.arc(inside),
            },
            Ast::Lift(inside) => moved(1, self.resolve(inside)),
            Ast::Lower(inside) => moved(-1, self.resolve(inside)),
            Ast::Mu(name, body, span) => {
                let description = Arc::new(self.under(Binder::Parameter(name), body));
                let name = Written(Arc::from(*name));
                self.at(span, Program::Recursive { name, description })
            }
            Ast::Given(type_of, span) => self.given(type_of, span),
            Ast::Use(name, span, native) => self.used(name, span, *native),
            Ast::Lambda { .. } => self.lambda(ast),
            Ast::Apply(function, argument, span) => self.application(function, argument, span),
            Ast::Operator(name, span, operands) => self.operator(name, span, operands),
            Ast::Project(inside, position, span) => {
                let projected = Program::Project {
                    index: *position,
                    of: self.arc(inside),
                };
                self.at(span, projected)
            }
            Ast::Get(inside, label, span) => {
                let looked = Program::Get {
                    label: (*label).into(),
                    of: self.arc(inside),
                };
                self.at(span, looked)
            }
            Ast::Field(label, content, span, _) => {
                let field = Program::Boxed {
                    label: Some((*label).into()),
                    content: self.arc(content),
                };
                self.at(span, field)
            }
            Ast::Tuple(parts, _) => self.joined(parts, Data::unit(), Program::Tuple),
            Ast::Sum(parts) => self.joined(parts, Data::nothing(), Program::Sum),
            Ast::Meet(parts) => self.joined(parts, Data::nothing(), Program::Meet),
            Ast::Define(statement, body) => {
                let value = match &statement.value {
                    Ast::Given(type_of, span) if written_labels(type_of).is_none() => {
                        Arc::new(self.named_given(statement.name, type_of, span))
                    }
                    _ => Arc::new(self.placed(&statement.value, &statement.value_span)),
                };
                let binder = Binder::Definition(statement.name, &statement.value);
                let body = Arc::new(self.under(binder, body));
                Program::Define {
                    name: Written(statement.name.into()),
                    value,
                    body,
                }
            }
        }
    }

    /// The parts joined two by two from the left; `empty` when there is none.
    fn joined(
        &mut self,
        parts: &'a [Ast<'s>],
        empty: Data,
        join: fn(Arc<Program>, Arc<Program>) -> Program,
    ) -> Program {
        let mut programs = parts.iter().map(|part| self.resolve(part));
        let Some(first) = programs.next() else {
            return Program::Constant(empty);
        };
        programs.fold(first, |joined, next| join(Arc::new(joined), Arc::new(next)))
    }

    /// `x => body`, `(x :: D) => body`, `(x :: A) -> B` and `A -> B`. A lambda's domain is on
    /// the level of its argument, one below where it is written [12.1]; the grammar writes an
    /// arrow's domain lifted, so that is the domain as written [14.1].
    fn lambda(&mut self, ast: &'a Ast<'s>) -> Program {
        let Ast::Lambda {
            parameter,
            domain,
            body,
            span,
            arrow,
            domain_span,
        } = ast
        else {
            unreachable!("lambda is called on a lambda")
        };
        let domain = match (domain.as_deref(), domain_span) {
            (Some(domain), at) => {
                let resolved = match (arrow, domain) {
                    (true, Ast::Lift(as_written)) => self.resolve(as_written),
                    _ => moved(-1, self.resolve(domain)),
                };
                match at {
                    Some(at) => self.at(at, resolved),
                    None => resolved,
                }
            }
            (None, _) => Program::Constant(ANY.clone()),
        };
        if *arrow && parameter.is_empty() {
            let arrow = Program::Arrow {
                from: Arc::new(domain),
                to: self.arc(body),
            };
            return self.at(span, arrow);
        }
        let body = self.under(Binder::Parameter(parameter), body);
        let lambda = key::sealed(Program::Lambda {
            parameter: Written(Arc::from(*parameter)),
            domain: Arc::new(domain),
            body: Arc::new(body),
        });
        self.at(span, lambda)
    }

    /// `f a`; `e :: T`, which the grammar writes as an application; and the formers written
    /// as applications, `unbox a` and `fold f a`.
    fn application(
        &mut self,
        function: &'a Ast<'s>,
        argument: &'a Ast<'s>,
        span: &Span,
    ) -> Program {
        if let Some(type_of) = ascribed_type(function) {
            let fit = Program::Fit {
                value: self.arc(argument),
                to: Arc::new(moved(-1, self.resolve(type_of))),
            };
            return self.at(span, fit);
        }
        if self.is_former(function, UNBOX) {
            let opened = Program::Unbox {
                label: None,
                of: self.arc(argument),
            };
            return self.at(span, opened);
        }
        if let Ast::Apply(former, handler, _) = function
            && self.is_former(former, FOLD)
        {
            let folded = Program::Fold {
                function: self.arc(handler),
                of: self.arc(argument),
            };
            return self.at(span, folded);
        }
        let applied = Program::Apply {
            function: self.arc(function),
            argument: self.arc(argument),
        };
        self.at(span, applied)
    }

    /// Whether `ast` is the name `former`, with nothing in scope of that name.
    fn is_former(&self, ast: &Ast, former: &str) -> bool {
        matches!(ast, Ast::Name(name, _) if *name == former)
            && !self.scope.iter().any(|binder| binder.name() == former)
    }

    /// `ast` at a place of its own written at `span`, unless it is at one already.
    fn placed(&mut self, ast: &'a Ast<'s>, span: &Span) -> Program {
        match self.resolve(ast) {
            placed @ Program::At(..) => placed,
            program => self.at(span, program),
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
        Program::At(Written(Place(place)), Arc::new(program))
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
                Binder::Broken(broken) if *broken == name => return nothing(),
                Binder::Hidden(_) | Binder::Broken(_) => {}
                found if found.name() == name => return Program::Variable(index),
                _ => index += 1,
            }
        }
        self.environment_value(name, span)
    }

    /// The environment's `name`: plain data as a constant, anything else read from around the
    /// program. `key`, unless the environment has one, is the key of the scope; the type of a
    /// given has none.
    fn environment_value(&mut self, name: &str, span: &Span) -> Program {
        if name == KEY && self.environment.get(name).is_none() {
            return match self.in_given_type {
                true => self.error(SyntaxError::GivenTypeUsesParameter {
                    name: name.into(),
                    span: span.clone(),
                }),
                false => key::pair(&key::pending()),
            };
        }
        let takes = match name {
            UNBOX => Some("unbox a"),
            FOLD => Some("fold f a"),
            _ => None,
        };
        if let Some(takes) = takes {
            return self.error(SyntaxError::FormerAlone {
                name: name.into(),
                takes,
                span: span.clone(),
            });
        }
        match self.environment.get(name) {
            Some(Value::Data { data, known: true }) => Program::Constant(data.clone()),
            Some(value) => self.read_from_around(name, value.clone()),
            None => self.error(SyntaxError::Unbound {
                name: name.into(),
                span: span.clone(),
                provided_by: self.host.and_then(|host| host.provider_of(name)),
            }),
        }
    }

    /// The variable of `value`, which the program reads from around it as `key`.
    fn read_from_around(&mut self, key: &str, value: Value) -> Program {
        let position = match self.read.iter().position(|(read, _)| read == key) {
            Some(position) => position,
            None => {
                self.read.push((key.to_owned(), value));
                self.read.len() - 1
            }
        };
        let inputs = if self.in_given_type {
            0
        } else {
            self.all_givens
        };
        Program::Variable(self.scope_depth() + inputs + position)
    }

    /// The binders around here that are variables of the program.
    fn scope_depth(&self) -> usize {
        let variable = |binder: &&Binder| !matches!(binder, Binder::Hidden(_) | Binder::Broken(_));
        self.scope.iter().filter(variable).count()
    }

    /// Records `error`; the program goes on with `!` in its place.
    fn error(&mut self, error: SyntaxError) -> Program {
        self.errors.push(error);
        nothing()
    }

    /// `T*`, or the environment's function `name` applied to the operands one at a time.
    fn operator(&mut self, name: &str, span: &Span, operands: &'a [Ast<'s>]) -> Program {
        if let (REPETITION, [of]) = (name, operands) {
            let many = Program::Many(self.arc(of));
            return self.at(span, many);
        }
        let function = self.environment_value(name, span);
        let applied = operands
            .iter()
            .fold(function, |function, operand| Program::Apply {
                function: Arc::new(function),
                argument: self.arc(operand),
            });
        self.at(span, applied)
    }

    /// The value of the module `name` from the host, or of its native side.
    fn used(&mut self, name: &str, span: &Span, native: bool) -> Program {
        let Some(host) = self.host else {
            return self.error(SyntaxError::UnknownModule {
                name: name.into(),
                span: span.clone(),
                known: Vec::new(),
            });
        };
        let value = match native {
            true => host.native_side(name),
            false => host.module(name),
        };
        match value {
            Ok(value) => {
                let side = if native { "native use" } else { "use" };
                self.read_from_around(&format!("{side} {name}"), value)
            }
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
        let type_of = self.given_type(type_of, span);
        let position = self.labelled_input(name, type_of, span);
        let input = Program::Variable(self.input_index(position));
        self.at(span, input)
    }

    /// A given: of a record type, the record of the inputs of its labels; else the next input
    /// of its own.
    fn given(&mut self, type_of: &'a Ast<'s>, span: &Span) -> Program {
        if self.in_given_type {
            return self.error(SyntaxError::GivenInGivenType { span: span.clone() });
        }
        let type_of = self.given_type(type_of, span);
        let Some(fields) = record::fields(&type_of) else {
            let position = self.givens.len();
            self.givens.push(Given {
                label: None,
                type_of,
                span: span.clone(),
            });
            let input = Program::Variable(self.input_index(position));
            return self.at(span, input);
        };
        let mut parts = Vec::new();
        for (label, content) in fields {
            let position = self.labelled_input(&label, content, span);
            parts.push(Program::Boxed {
                label: Some(label.as_str().into()),
                content: Arc::new(Program::Variable(self.input_index(position))),
            });
        }
        let first = parts.remove(0);
        let record = parts.into_iter().fold(first, |record, field| {
            Program::Tuple(Arc::new(record), Arc::new(field))
        });
        self.at(span, record)
    }

    /// The input of `label`: the one of an earlier given, which must have the same type, or a
    /// new one.
    fn labelled_input(&mut self, label: &str, type_of: Value, span: &Span) -> usize {
        let earlier = self
            .givens
            .iter()
            .position(|g| g.label.as_deref() == Some(label));
        let Some(position) = earlier else {
            self.givens.push(Given {
                label: Some(label.to_owned()),
                type_of,
                span: span.clone(),
            });
            return self.givens.len() - 1;
        };
        let first = &self.givens[position];
        if !same_type(&first.type_of, &type_of) {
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
        (self.scope_depth() + self.all_givens).wrapping_sub(1 + position)
    }

    /// The type of a given: `type_of` run in the definitions in scope that use no parameter
    /// and no given, each resolved again around it, the rest hidden. `!` when it has errors.
    fn given_type(&mut self, type_of: &'a Ast<'s>, span: &Span) -> Value {
        let errors = self.errors.len();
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
                    values.push((binder.name(), program));
                    self.scope.push(*binder);
                }
                Closed::Open => self.scope.push(Binder::Hidden(binder.name())),
                Closed::Broken => self.scope.push(Binder::Broken(binder.name())),
            }
        }
        let body = self.resolve(type_of);
        self.in_given_type = false;
        self.scope = outer;
        if self.errors.len() > errors {
            return Value::nothing();
        }
        let program = values
            .into_iter()
            .rev()
            .fold(body, |body, (name, value)| Program::Define {
                name: Written(name.into()),
                value: Arc::new(value),
                body: Arc::new(body),
            });
        let around: Vec<Value> = self
            .read
            .iter()
            .rev()
            .map(|(_, value)| value.clone())
            .collect();
        match run(&program.without_places(), &around) {
            Ok(ran) => ran.value,
            Err(error) => {
                self.errors.push(SyntaxError::GivenType {
                    span: span.clone(),
                    error,
                });
                Value::nothing()
            }
        }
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

/// Whether two types of one label are the same type.
fn same_type(first: &Value, second: &Value) -> bool {
    match (first, second) {
        (Value::Data { data, .. }, Value::Data { data: other, .. }) => {
            data.same(other).unwrap_or(false)
        }
        _ => first == second,
    }
}

/// The givens written in `ast`, outside the types of givens.
fn count_givens(ast: &Ast) -> usize {
    let count = |parts: &[&Ast]| parts.iter().map(|a| count_givens(a)).sum::<usize>();
    match ast {
        Ast::Number(..)
        | Ast::Text(..)
        | Ast::Name(..)
        | Ast::Levelled(..)
        | Ast::Bare(..)
        | Ast::Use(..) => 0,
        Ast::Given(..) => 1,
        Ast::Boxed(a)
        | Ast::Lift(a)
        | Ast::Lower(a)
        | Ast::Mu(_, a, _)
        | Ast::Project(a, _, _)
        | Ast::Get(a, _, _)
        | Ast::Field(_, a, _, _) => count_givens(a),
        Ast::Lambda { domain, body, .. } => {
            domain.as_deref().map_or(0, count_givens) + count_givens(body)
        }
        Ast::Apply(a, b, _) => count(&[a, b]),
        Ast::Operator(_, _, parts) | Ast::Tuple(parts, _) | Ast::Sum(parts) | Ast::Meet(parts) => {
            parts.iter().map(count_givens).sum()
        }
        Ast::Define(statement, body) => count(&[&statement.value, body]),
    }
}
