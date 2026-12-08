//! Names to de Bruijn indices: an `Ast` becomes a program of the core. A name is every lambda
//! parameter, recursive type and definition of that name in scope, and the environment's, joined
//! by `|` (`scope.rs`); every
//! application, projection, label lookup, ascription, label, lambda and given is wrapped in a place
//! whose span is kept. A keyword is its former, a base type its data, `key` the scope's key. The program's
//! free variables are what it reads from around it: the modules it uses and the values of the
//! environment that are not plain data; plain data is a constant. A given is the field of the
//! parameter `givens.rs` makes for it; a given in the type of a given is an error. Knows the AST,
//! the core's programs and the host. A `native def` is what the host declares under its name: a
//! value, or a function on data, which is the lambdas over the domains of its type around the
//! host's operation, given the result type of its type as its bound. Over 300 lines: one walk
//! over the syntax tree, a case per construct.

use std::sync::Arc;

use nagelfluh_core::{
    data::{Data, Leaf, Seal, Token},
    deep,
    program::{Operator, Place, Program, Written},
    value::Value,
};

use crate::host::{Declared, Host, ModuleError};

use super::{
    ANY, Environment, SyntaxError, core_type,
    grammar::{Ast, Binding, Named, Span, Spanned, Statement},
    key, record,
    scope::{Known, Scope, Scopes},
    warnings::{Warning, WarningKind},
};

/// What resolving gave: the program, its places and the names in scope at each, what it reads
/// from around it, and the errors.
pub struct Resolved {
    pub warnings: Vec<Warning>,
    pub program: Program,
    pub places: Vec<Span>,
    pub scopes: Scopes,
    pub read: Vec<Value>,
    pub errors: Vec<SyntaxError>,
}

/// `ast` as a program, which is a scope, its `key` sealed by `seal`: under `key::pending()`,
/// by the digest of the scope it is written in.
pub fn resolve(ast: &Ast, environment: &Environment, host: Option<&Host>, seal: Seal) -> Resolved {
    let mut resolver = Resolver {
        environment,
        host,
        seal,
        scope: Scope::default(),
        places: Vec::new(),
        read: Vec::new(),
        failed: Vec::new(),
        errors: Vec::new(),
        warnings: Vec::new(),
    };
    let program = key::sealed_program(resolver.resolve(ast));
    Resolved {
        warnings: resolver.warnings,
        program,
        places: resolver.places,
        scopes: resolver.scope.recorded(),
        read: resolver.read.into_iter().map(|(_, value)| value).collect(),
        errors: resolver.errors,
    }
}

struct Resolver<'a> {
    environment: &'a Environment,
    host: Option<&'a Host>,
    /// What `key` is sealed by.
    seal: Seal,
    /// The binders around what is being resolved: parameters of lambdas, recursive types and
    /// definitions (`scope.rs`).
    scope: Scope,
    places: Vec<Span>,
    /// What the program reads from around it, each under the name it is read by.
    read: Vec<(String, Value)>,
    /// The modules that failed to load, reported once though read twice: in the type of a
    /// given and in the program's body.
    failed: Vec<String>,
    errors: Vec<SyntaxError>,
    warnings: Vec<Warning>,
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

impl<'a, 's> Resolver<'a> {
    /// `ast` as a program: a walk as deep as the tree, so each level through `deep`.
    fn resolve(&mut self, ast: &'a Ast) -> Program {
        deep(|| self.resolved(ast))
    }

    /// Over 60 lines: one arm per construct of the syntax.
    fn resolved(&mut self, ast: &'a Ast) -> Program {
        match ast {
            Ast::Name(name, span) => self.name(name, span),
            Ast::Levelled(name, _, span) => self.error(SyntaxError::NoLevels {
                name: name.clone(),
                span: span.clone(),
            }),
            Ast::Base(name, level, span) => match core_type(name, *level) {
                Some(value) => Program::Constant(value),
                None => self.error(SyntaxError::Level {
                    name: name.clone(),
                    span: span.clone(),
                }),
            },
            Ast::Bare(name, level, _) => leaf(Token::name(name), *level),
            Ast::Key(_) => key::pair(&self.seal),
            Ast::Unbox(of, span) => {
                let opened = Program::Unbox {
                    label: None,
                    of: self.arc(of),
                };
                self.at(span, opened)
            }
            Ast::Fold(function, of, span) => {
                let folded = Program::Fold {
                    function: self.arc(function),
                    of: self.arc(of),
                };
                self.at(span, folded)
            }
            Ast::Ascribed(value, type_of, span, _) => {
                let fit = Program::Fit {
                    value: self.arc(value),
                    to: Arc::new(moved(-1, self.resolve(type_of))),
                };
                self.at(span, fit)
            }
            Ast::Many(of, span) => {
                let many = Program::Many(self.arc(of));
                self.at(span, many)
            }
            Ast::Boxed(inside, _) => Program::Boxed {
                label: None,
                content: self.arc(inside),
            },
            Ast::Lift(inside, _) => moved(1, self.resolve(inside)),
            Ast::Lower(inside, _) => moved(-1, self.resolve(inside)),
            Ast::Mu(name, body, span) => {
                let description = Arc::new(self.under(name, body));
                let name = Written(Arc::from(name.as_str()));
                self.at(span, Program::Recursive { name, description })
            }
            Ast::Lambda { .. } => self.lambda(ast),
            Ast::Arrow { .. } => self.arrow(ast),
            Ast::Apply(function, argument, span) => self.application(function, argument, span),
            Ast::Project(inside, position, span) => {
                let projected = Program::Project {
                    index: *position,
                    of: self.arc(inside),
                };
                self.at(span, projected)
            }
            Ast::Get(inside, label, span) => {
                let looked = Program::Get {
                    label: label.as_str().into(),
                    of: self.arc(inside),
                };
                self.at(span, looked)
            }
            Ast::Field {
                label,
                content,
                span,
                ..
            } => {
                let field = Program::Boxed {
                    label: Some(label.as_str().into()),
                    content: self.arc(content),
                };
                self.at(span, field)
            }
            Ast::Tuple(parts, ..) => self.joined(parts, Data::unit(), Program::Tuple),
            Ast::Sum(parts, _) => self.joined(parts, Data::nothing(), Program::Sum),
            Ast::Meet(parts, _) => self.joined(parts, Data::nothing(), Program::Meet),
            Ast::Define(statement, body) => self.statement(statement, body),
        }
    }

    /// `statement` in front of `body`: what it binds in scope over `body`.
    fn statement(&mut self, statement: &'a Statement, body: &'a Ast) -> Program {
        let (name, value, known) = match &statement.binding {
            Binding::UseAll { record } => return self.use_all(record, body),
            Binding::Mod { name, native } => {
                let (program, value) = self.module(&name.name, &name.span, *native);
                (name, program, value.map_or(Known::Nothing, Known::Value))
            }
            Binding::Use { name, path } => {
                let program = self.resolve(&path.ast);
                (name, program.clone(), Known::Program(program))
            }
            Binding::Def {
                name,
                type_of,
                value: Some(value),
            } => {
                let program = self.defined(Some(type_of), value);
                (name, program.clone(), Known::Program(program))
            }
            Binding::Def {
                name,
                type_of,
                value: None,
            } => {
                let program = self.native(name, type_of);
                (name, program.clone(), Known::Program(program))
            }
            Binding::Let {
                name,
                type_of,
                value,
            } => {
                let program = self.defined(type_of.as_ref(), value);
                (name, program.clone(), Known::Program(program))
            }
            // A given of a file is a parameter of the rest of it (`root.rs`); one written in a
            // term, which the grammar has named an error, stands for nothing.
            Binding::Given { name, type_of } => {
                let program = self.at(&type_of.span, Program::Constant(Data::nothing()));
                (name, program.clone(), Known::Program(program))
            }
        };
        let place = match &value {
            Program::At(place, _) => Some(place.0),
            _ => None,
        };
        let body = Arc::new(self.under_known(&name.name, place, known, body));
        Program::Define {
            name: Written(name.name.as_str().into()),
            value: Arc::new(value),
            body,
        }
    }

    /// The value of a `def` or a `let`, at its place; with a type, tested against it, what does not
    /// fit dropped and found, and then restricted to it: a function is the function on the
    /// domain its type gives [14.12], data stays as it is. `e :: T` in a term only tests.
    fn defined(&mut self, type_of: Option<&'a Spanned>, value: &'a Spanned) -> Program {
        let Some(type_of) = type_of else {
            return self.placed(&value.ast, &value.span);
        };
        let value_program = self.resolve(&value.ast);
        self.typed(type_of, value_program, &value.span)
    }

    /// `value` tested against `type_of` and restricted to it, as `defined` says, at `span`.
    fn typed(&mut self, type_of: &'a Spanned, value: Program, span: &Span) -> Program {
        let to = Arc::new(moved(-1, self.resolve(&type_of.ast)));
        let fit = Program::Fit {
            value: Arc::new(value),
            to: to.clone(),
        };
        let restricted = Program::Meet(Arc::new(fit), to);
        self.at(span, restricted)
    }

    /// `native def name :: type_of`: what the host declares under the name, of that type.
    fn native(&mut self, name: &Named, type_of: &'a Spanned) -> Program {
        let declared = self.host.and_then(|host| host.declared(&name.name));
        let value = match declared {
            None => {
                return self.error(SyntaxError::NotNative {
                    name: name.name.clone(),
                    span: name.span.clone(),
                });
            }
            Some(Declared::Value(value)) => {
                self.read_from_around(&format!("native {}", name.name), value)
            }
            Some(Declared::Function { operator, arity }) => {
                let (domains, result) = arrows(&type_of.ast);
                if domains.len() != arity {
                    return self.error(SyntaxError::NativeArity {
                        name: name.name.clone(),
                        arity,
                        span: type_of.span.clone(),
                    });
                }
                self.native_function(&operator, &domains, 0, result)
            }
        };
        self.typed(type_of, value, &name.span)
    }

    /// The lambdas over `parameters` from `index` on around `operator`, given `result` as its
    /// bound and then every parameter, the first outermost. A parameter is in scope under a name
    /// no source text can write; in the domains after it and in `result`, its written name is
    /// its argument lifted (`with_lifted`).
    fn native_function(
        &mut self,
        operator: &Operator,
        parameters: &[(Option<&'a str>, &'a Ast)],
        index: usize,
        result: &'a Ast,
    ) -> Program {
        let Some((parameter, domain)) = parameters.get(index) else {
            let bound = moved(-1, self.with_lifted(parameters, result));
            let arguments = (0..parameters.len()).rev().map(Program::Variable);
            return Program::Operate {
                operator: operator.clone(),
                level: 0,
                arguments: std::iter::once(bound).chain(arguments).collect(),
            };
        };
        let domain = moved(-1, self.with_lifted(&parameters[..index], domain));
        self.scope
            .enter(ARGUMENT, None, Known::Within(domain.clone()));
        let body = self.native_function(operator, parameters, index + 1, result);
        self.scope.leave();
        key::sealed(Program::Lambda {
            parameter: Written(Arc::from(parameter.unwrap_or(ARGUMENT))),
            domain: Arc::new(domain),
            body: Arc::new(body),
        })
    }

    /// `ast`, written in a type after `parameters`, which are bound innermost last: each named
    /// one is in scope under its name as its argument lifted, as in `(x :: A) -> B` [14.1].
    fn with_lifted(&mut self, parameters: &[(Option<&'a str>, &'a Ast)], ast: &'a Ast) -> Program {
        let named: Vec<(usize, &str)> = parameters
            .iter()
            .enumerate()
            .filter_map(|(position, (name, _))| Some((position, (*name)?)))
            .collect();
        // Parameter `position` is `last - position` binders out, past the lifts made before.
        let last = parameters.len().saturating_sub(1);
        let lifted =
            |made: usize, position: usize| moved(1, Program::Variable(last - position + made));
        for (_, name) in &named {
            self.scope.enter(name, None, Known::Nothing);
        }
        let mut program = self.resolve(ast);
        for (made, (position, name)) in named.iter().enumerate().rev() {
            self.scope.leave();
            program = Program::Define {
                name: Written(Arc::from(*name)),
                value: Arc::new(lifted(made, *position)),
                body: Arc::new(program),
            };
        }
        program
    }

    /// `use e.*` in front of `body`: every label every value of `e` has, bound to what `e` holds
    /// under it. The labels must be known where the `use` is written.
    fn use_all(&mut self, record: &'a Spanned, body: &'a Ast) -> Program {
        let span = &record.span;
        let record = self.resolve(&record.ast);
        let depth = self.scope.depth();
        let Some(known) = self.static_value(&record, depth) else {
            self.errors
                .push(SyntaxError::UnknownLabels { span: span.clone() });
            return self.resolve(body);
        };
        let (labels, left_out) = record::labels_every_value_has(&known);
        if !left_out.is_empty() {
            self.warnings.push(Warning {
                kind: WarningKind::UseLeavesOut(left_out),
                span: span.clone(),
            });
        }
        let fields: Vec<(String, Value)> = labels
            .into_iter()
            .filter_map(|label| {
                let value = known.got(&Some(label.as_str().into())).ok()?;
                Some((label, value))
            })
            .collect();
        self.scope.enter(USED, None, Known::Value(known.clone()));
        for (label, value) in &fields {
            self.scope.enter(label, None, Known::Value(value.clone()));
        }
        let mut program = self.resolve(body);
        for (position, (label, _)) in fields.iter().enumerate().rev() {
            self.scope.leave();
            program = Program::Define {
                name: Written(Arc::from(label.as_str())),
                value: Arc::new(Program::Get {
                    label: label.as_str().into(),
                    of: Arc::new(Program::Variable(position)),
                }),
                body: Arc::new(program),
            };
        }
        self.scope.leave();
        Program::Define {
            name: Written(Arc::from(USED)),
            value: Arc::new(record),
            body: Arc::new(program),
        }
    }

    /// The value `program` has, resolved under `depth` binders, when what it reads is known
    /// where it is written: what a `use e.*` asks of `e`.
    fn static_value(&self, program: &Program, depth: usize) -> Option<Value> {
        let reads = self.read.len();
        let total = depth + reads;
        let mut inputs = vec![Value::nothing(); total];
        for variable in program.free_variables() {
            let value = match variable < depth {
                true => self.known_value(depth - 1 - variable)?,
                false => self.read.get(variable - depth)?.1.clone(),
            };
            inputs[total - 1 - variable] = value;
        }
        let ran = nagelfluh_core::run::run(&program.without_places(), &inputs).ok()?;
        Some(ran.value)
    }

    /// What the binder at `position`, counted from the outermost, is known to be.
    fn known_value(&self, position: usize) -> Option<Value> {
        match self.scope.known(position).clone() {
            Known::Nothing => None,
            Known::Value(value) => Some(value),
            Known::Program(program) => self.static_value(&program, position),
            Known::Within(domain) => self.static_value(&domain, position)?.bounded().ok(),
        }
    }

    /// The parts joined two by two from the left; `empty` when there is none.
    fn joined(
        &mut self,
        parts: &'a [Ast],
        empty: Data,
        join: fn(Arc<Program>, Arc<Program>) -> Program,
    ) -> Program {
        let mut programs = parts.iter().map(|part| self.resolve(part));
        let Some(first) = programs.next() else {
            return Program::Constant(empty);
        };
        programs.fold(first, |joined, next| join(Arc::new(joined), Arc::new(next)))
    }

    /// `x => body` and `(x :: D) => body`. A lambda's domain is on the level of its argument,
    /// one below where it is written [12.1]; without one it is `Any`.
    fn lambda(&mut self, ast: &'a Ast) -> Program {
        let Ast::Lambda {
            parameter,
            domain,
            body,
            span,
            domain_span,
            ..
        } = ast
        else {
            unreachable!("lambda is called on a lambda")
        };
        let domain = match (domain.as_deref(), domain_span) {
            (Some(domain), Some(at)) => {
                let resolved = moved(-1, self.resolve(domain));
                self.at(at, resolved)
            }
            (Some(domain), None) => moved(-1, self.resolve(domain)),
            (None, _) => Program::Constant(ANY.clone()),
        };
        self.function(parameter, domain, body, span)
    }

    /// `A -> B`, and `(x :: A) -> B`, the function `(x :: lift A) => B`: the domain of a
    /// function type is the type of its arguments as written [14.1].
    fn arrow(&mut self, ast: &'a Ast) -> Program {
        let Ast::Arrow {
            parameter,
            domain,
            codomain,
            span,
            domain_span,
        } = ast
        else {
            unreachable!("arrow is called on an arrow")
        };
        let resolved = self.resolve(domain);
        let domain = self.at(domain_span, resolved);
        match parameter {
            Some(parameter) => self.function(parameter, domain, codomain, span),
            None => {
                let arrow = Program::Arrow {
                    from: Arc::new(domain),
                    to: self.arc(codomain),
                };
                self.at(span, arrow)
            }
        }
    }

    /// The function of `parameter` on `domain` whose result is `body`, written at `span`.
    fn function(
        &mut self,
        parameter: &'s str,
        domain: Program,
        body: &'a Ast,
        span: &Span,
    ) -> Program {
        let body = self.under_known(parameter, None, Known::Within(domain.clone()), body);
        let lambda = key::sealed(Program::Lambda {
            parameter: Written(Arc::from(parameter)),
            domain: Arc::new(domain),
            body: Arc::new(body),
        });
        self.at(span, lambda)
    }

    /// `f a`
    fn application(&mut self, function: &'a Ast, argument: &'a Ast, span: &Span) -> Program {
        let applied = Program::Apply {
            function: self.arc(function),
            argument: self.arc(argument),
        };
        self.at(span, applied)
    }

    /// `ast` at a place of its own written at `span`, unless it is at one already.
    fn placed(&mut self, ast: &'a Ast, span: &Span) -> Program {
        match self.resolve(ast) {
            placed @ Program::At(..) => placed,
            program => self.at(span, program),
        }
    }

    fn arc(&mut self, ast: &'a Ast) -> Arc<Program> {
        Arc::new(self.resolve(ast))
    }

    /// `ast` with `name` in scope, a name whose value is not known here.
    fn under(&mut self, name: &'s str, ast: &'a Ast) -> Program {
        self.under_known(name, None, Known::Nothing, ast)
    }

    /// `ast` with `name` in scope, its value at `value` when it is defined, known as `known`.
    fn under_known(
        &mut self,
        name: &'s str,
        value: Option<Place>,
        known: Known,
        ast: &'a Ast,
    ) -> Program {
        self.scope.enter(name, value, known);
        let program = self.resolve(ast);
        self.scope.leave();
        program
    }

    /// `program` at a new place written at `span`.
    fn at(&mut self, span: &Span, program: Program) -> Program {
        let place = u32::try_from(self.places.len()).expect("fewer places than characters");
        self.places.push(span.clone());
        self.scope.place();
        Program::At(Written(Place(place)), Arc::new(program))
    }

    /// A name: every definition of it in scope joined, each binder by its de Bruijn index and
    /// the environment's value when it has one (`scope.rs`).
    fn name(&mut self, name: &str, span: &Span) -> Program {
        let mut definitions: Vec<Program> = self
            .scope
            .variables(name)
            .into_iter()
            .map(Program::Variable)
            .collect();
        if definitions.is_empty() || self.environment.contains_key(name) {
            definitions.push(self.environment_value(name, span));
        }
        let mut definitions = definitions.into_iter();
        let first = definitions
            .next()
            .expect("a name is defined, or its error is recorded");
        definitions.fold(first, |joined, next| {
            Program::Sum(Arc::new(joined), Arc::new(next))
        })
    }

    /// The environment's `name`: plain data as a constant, anything else read from around the
    /// program.
    fn environment_value(&mut self, name: &str, span: &Span) -> Program {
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
        Program::Variable(self.scope.depth() + position)
    }

    /// Records `error`; the program goes on with `!` in its place.
    fn error(&mut self, error: SyntaxError) -> Program {
        self.errors.push(error);
        nothing()
    }

    /// The root of the module `name` from the host, or its native side, and its value when it
    /// has one.
    fn module(&mut self, name: &str, span: &Span, native: bool) -> (Program, Option<Value>) {
        let Some(host) = self.host else {
            let unknown = SyntaxError::UnknownModule {
                name: name.into(),
                span: span.clone(),
                known: Vec::new(),
            };
            return (self.error(unknown), None);
        };
        let value = match native {
            true => host.native_side(name),
            false => host.module(name),
        };
        let side = if native { "native mod" } else { "mod" };
        let read = format!("{side} {name}");
        if self.failed.contains(&read) {
            return (nothing(), None);
        }
        if value.is_err() {
            self.failed.push(read.clone());
        }
        match value {
            Ok(value) => (self.read_from_around(&read, value.clone()), Some(value)),
            Err(ModuleError::Unknown { known, .. }) => {
                let unknown = SyntaxError::UnknownModule {
                    name: name.into(),
                    span: span.clone(),
                    known,
                };
                (self.error(unknown), None)
            }
            Err(error) => {
                let failed = SyntaxError::Module {
                    name: name.into(),
                    span: span.clone(),
                    error: Box::new(error),
                };
                (self.error(failed), None)
            }
        }
    }
}

/// The name `use e.*` binds `e` to while it binds its labels; no source text can write it.
const USED: &str = "‹use›";

/// The name a parameter of a native function not named in its type is in scope under; no
/// source text can write it.
const ARGUMENT: &str = "‹argument›";

/// The domains of the arrows of `type_of`, each with its parameter when it is named, and the
/// type of the result after the last.
fn arrows(type_of: &Ast) -> (Vec<(Option<&str>, &Ast)>, &Ast) {
    let mut domains = Vec::new();
    let mut result = type_of;
    while let Ast::Arrow {
        parameter,
        domain,
        codomain,
        ..
    } = result
    {
        domains.push((parameter.as_deref(), &**domain));
        result = codomain;
    }
    (domains, result)
}
