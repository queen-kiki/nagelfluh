//! Names to de Bruijn indices: an `Ast` becomes a program of the core. A name is the innermost
//! lambda parameter, recursive type or definition of that name, else the environment's; every
//! application, projection, label lookup, ascription, label, lambda and given is wrapped in a place
//! whose span is kept. `unbox a` and `fold f a` are the formers, not applications.  The program's
//! free variables are what it reads from around it: the modules it uses and the values of the
//! environment that are not plain data; plain data is a constant. A given is the field of the
//! parameter `givens.rs` makes for it; a given in the type of a given is an error. Knows the AST,
//! the core's programs and the host. Over 300 lines: one walk over the syntax tree, a case per
//! construct.

use std::sync::Arc;

use nagelfluh_core::{
    data::{Data, Leaf, Token},
    deep,
    program::{Place, Program, Written},
    value::Value,
};

use crate::host::{Host, ModuleError};

use super::{
    ANY, Environment, FOLD, REPETITION, SyntaxError, UNBOX, core_type,
    format::ascribed_type,
    grammar::{Ast, Span},
    key::{self, KEY},
    names::Scopes,
};

/// What resolving gave: the program, its places and the names in scope at each, what it reads
/// from around it, and the errors.
pub struct Resolved {
    pub program: Program,
    pub places: Vec<Span>,
    pub scopes: Scopes,
    pub read: Vec<Value>,
    pub errors: Vec<SyntaxError>,
}

/// `ast` as a program, which is a scope: the keys written in it are sealed by its digest.
pub fn resolve(ast: &Ast, environment: &Environment, host: Option<&Host>) -> Resolved {
    let mut resolver = Resolver {
        environment,
        host,
        scope: Vec::new(),
        scopes: Scopes::default(),
        chain: None,
        places: Vec::new(),
        read: Vec::new(),
        failed: Vec::new(),
        errors: Vec::new(),
    };
    let program = key::sealed_program(resolver.resolve(ast));
    Resolved {
        program,
        places: resolver.places,
        scopes: resolver.scopes,
        read: resolver.read.into_iter().map(|(_, value)| value).collect(),
        errors: resolver.errors,
    }
}

struct Resolver<'a, 's> {
    environment: &'a Environment,
    host: Option<&'a Host>,
    /// The names in scope: parameters of lambdas, recursive types and definitions.
    scope: Vec<&'s str>,
    /// The same, with where each definition's value is, for each place (`names.rs`).
    scopes: Scopes,
    /// The innermost entry of `scopes` in scope here.
    chain: Option<usize>,
    places: Vec<Span>,
    /// What the program reads from around it, each under the name it is read by.
    read: Vec<(String, Value)>,
    /// The modules that failed to load, reported once though read twice: in the type of a
    /// given and in the program's body.
    failed: Vec<String>,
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
                let description = Arc::new(self.under(name, body));
                let name = Written(Arc::from(*name));
                self.at(span, Program::Recursive { name, description })
            }
            Ast::Given(_, span) => self.error(SyntaxError::GivenInGivenType { span: span.clone() }),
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
                let value = self.placed(&statement.value, &statement.value_span);
                let place = match &value {
                    Program::At(place, _) => Some(place.0),
                    _ => None,
                };
                let value = Arc::new(value);
                let body = Arc::new(self.under_valued(statement.name, place, body));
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
        let body = self.under(parameter, body);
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
        matches!(ast, Ast::Name(name, _) if *name == former) && !self.scope.contains(&former)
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

    /// `ast` with `name` in scope, a name whose value is not known here.
    fn under(&mut self, name: &'s str, ast: &'a Ast<'s>) -> Program {
        self.under_valued(name, None, ast)
    }

    /// `ast` with `name` in scope, its value at `value` when it is defined.
    fn under_valued(&mut self, name: &'s str, value: Option<Place>, ast: &'a Ast<'s>) -> Program {
        self.scope.push(name);
        let outer = self.chain;
        self.chain = Some(self.scopes.bind(name, value, outer));
        let program = self.resolve(ast);
        self.chain = outer;
        self.scope.pop();
        program
    }

    /// `program` at a new place written at `span`.
    fn at(&mut self, span: &Span, program: Program) -> Program {
        let place = u32::try_from(self.places.len()).expect("fewer places than characters");
        self.places.push(span.clone());
        self.scopes.place(self.chain);
        Program::At(Written(Place(place)), Arc::new(program))
    }

    /// A name: the nearest binder of it by its de Bruijn index, else the environment's value.
    fn name(&mut self, name: &str, span: &Span) -> Program {
        match self.scope.iter().rev().position(|bound| *bound == name) {
            Some(index) => Program::Variable(index),
            None => self.environment_value(name, span),
        }
    }

    /// The environment's `name`: plain data as a constant, anything else read from around the
    /// program. `key`, unless the environment has one, is the key of the scope.
    fn environment_value(&mut self, name: &str, span: &Span) -> Program {
        if name == KEY && self.environment.get(name).is_none() {
            return key::pair(&key::pending());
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
            None => match self.host.and_then(|host| host.absent(name)) {
                Some(why) => self.error(SyntaxError::Absent {
                    name: name.into(),
                    why,
                    span: span.clone(),
                }),
                None => self.error(SyntaxError::Unbound {
                    name: name.into(),
                    span: span.clone(),
                    provided_by: self.host.and_then(|host| host.provider_of(name)),
                }),
            },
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
        Program::Variable(self.scope.len() + position)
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
        let side = if native { "native use" } else { "use" };
        let read = format!("{side} {name}");
        if self.failed.contains(&read) {
            return nothing();
        }
        if value.is_err() {
            self.failed.push(read.clone());
        }
        match value {
            Ok(value) => self.read_from_around(&read, value),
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
}
