//! Programs (SPEC section 13): terms still to be computed. A program is a variable, a constant
//! normal form, or a former applied to programs. The formers are the closed list of the
//! specification's `Term`, so a program is an enum and not a `Symbol`; the normal-form symbols
//! never hold a program, except the body of a closure. Also `up`, a program one level up, and
//! places, where findings are reported. Knows normal forms only as constants; evaluating a
//! program is `evaluation.rs`.

use std::{
    fmt::{self, Display, Formatter},
    sync::{Arc, LazyLock},
};

use crate::kernel::{lift::lift_normal_form, term::Term};

/// Where in a program a finding is: an identifier chosen by whoever builds the program (the
/// parser maps it to a span; tests use integers). The kernel only compares and returns it.
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash, PartialOrd, Ord)]
pub struct Place(pub u32);

/// A program. Variables are de Bruijn indices: `Variable(0)` is the parameter of the nearest
/// enclosing lambda, or the innermost value of the environment outside every lambda.
#[derive(PartialEq, Clone, Debug)]
pub enum Program {
    Variable(usize),
    /// A normal form.
    Constant(Term),
    Tuple(Vec<Program>),
    Sum(Vec<Program>),
    Boxed(Arc<Program>),
    Lift(Arc<Program>),
    Project(Arc<Program>, usize),
    Get(Arc<Program>, Arc<str>),
    /// `t.l@n`: the label on level n only.
    GetAt(Arc<Program>, Arc<str>, u32),
    /// `l: content`, the box `{l@n, content}` with n the level the content's value is on, the
    /// lowest when it is on several (a finding), `unlevelled` when it has no names.
    Field {
        name: Arc<str>,
        content: Arc<Program>,
        unlevelled: u32,
    },
    Apply(Arc<Program>, Arc<Program>),
    /// `term :: type_of`: the part of `term` that fits `type_of`, the identity on `type_of`
    /// applied, except that dropping a part is what it is for and reports nothing.
    Ascribe {
        term: Arc<Program>,
        type_of: Arc<Program>,
    },
    /// `x = value; body`: `body` with `Variable(0)` bound to the value directly, not a function
    /// applied, so a value `!` does not make the body `!`.
    Define {
        value: Arc<Program>,
        body: Arc<Program>,
    },
    /// `(x :: domain) => body`; `domain` is outside the binder, `body` inside.
    Lambda {
        domain: Arc<Program>,
        body: Arc<Program>,
    },
    /// `program`, written at `place`: what is found while evaluating it, outside any nearer
    /// place and outside the bodies of the functions it applies, is reported there.
    At(Place, Arc<Program>),
}

impl Program {
    /// `(x :: domain) => body`.
    pub fn lambda(domain: Program, body: Program) -> Program {
        Program::Lambda {
            domain: Arc::new(domain),
            body: Arc::new(body),
        }
    }

    /// `program` at `place`.
    pub fn at(place: u32, program: Program) -> Program {
        Program::At(Place(place), Arc::new(program))
    }

    /// `function argument`.
    pub fn apply(function: Program, argument: Program) -> Program {
        Program::Apply(Arc::new(function), Arc::new(argument))
    }

    /// `up program` (SPEC section 13, `Term.up`): every constant lifted, every lambda domain
    /// lifted by lifting the program that computes it, the fixed levels of a label and of a
    /// lookup by level one up, nothing else changed.
    pub fn up(&self) -> Program {
        let up = |p: &Arc<Program>| Arc::new(p.up());
        match self {
            Program::Variable(index) => Program::Variable(*index),
            Program::Constant(term) => Program::Constant(lift_normal_form(term)),
            Program::Tuple(parts) => Program::Tuple(parts.iter().map(Program::up).collect()),
            Program::Sum(parts) => Program::Sum(parts.iter().map(Program::up).collect()),
            Program::Boxed(inside) => Program::Boxed(up(inside)),
            Program::Lift(inside) => Program::Lift(up(inside)),
            Program::Project(inside, position) => Program::Project(up(inside), *position),
            Program::Get(inside, name) => Program::Get(up(inside), name.clone()),
            Program::GetAt(inside, name, level) => {
                Program::GetAt(up(inside), name.clone(), level + 1)
            }
            Program::Field {
                name,
                content,
                unlevelled,
            } => Program::Field {
                name: name.clone(),
                content: up(content),
                unlevelled: unlevelled + 1,
            },
            Program::Apply(function, argument) => Program::Apply(up(function), up(argument)),
            Program::Ascribe { term, type_of } => Program::Ascribe {
                term: up(term),
                type_of: up(type_of),
            },
            Program::Define { value, body } => Program::Define {
                value: up(value),
                body: up(body),
            },
            Program::Lambda { domain, body } => Program::Lambda {
                domain: up(domain),
                body: up(body),
            },
            Program::At(place, inside) => Program::At(*place, up(inside)),
        }
    }

    /// The program with every place taken out: what a module offers, so that findings in its
    /// functions are reported where they are applied, not at places of another file.
    pub fn without_places(&self) -> Program {
        crate::kernel::eval::deep(|| self.places_taken())
    }

    fn places_taken(&self) -> Program {
        let taken = |p: &Arc<Program>| Arc::new(p.without_places());
        match self {
            Program::At(_, inside) => inside.without_places(),
            Program::Variable(index) => Program::Variable(*index),
            Program::Constant(term) => Program::Constant(term.clone()),
            Program::Tuple(parts) => {
                Program::Tuple(parts.iter().map(Program::without_places).collect())
            }
            Program::Sum(parts) => {
                Program::Sum(parts.iter().map(Program::without_places).collect())
            }
            Program::Boxed(inside) => Program::Boxed(taken(inside)),
            Program::Lift(inside) => Program::Lift(taken(inside)),
            Program::Project(inside, position) => Program::Project(taken(inside), *position),
            Program::Get(inside, name) => Program::Get(taken(inside), name.clone()),
            Program::GetAt(inside, name, level) => {
                Program::GetAt(taken(inside), name.clone(), *level)
            }
            Program::Field {
                name,
                content,
                unlevelled,
            } => Program::Field {
                name: name.clone(),
                content: taken(content),
                unlevelled: *unlevelled,
            },
            Program::Apply(function, argument) => Program::Apply(taken(function), taken(argument)),
            Program::Ascribe { term, type_of } => Program::Ascribe {
                term: taken(term),
                type_of: taken(type_of),
            },
            Program::Define { value, body } => Program::Define {
                value: taken(value),
                body: taken(body),
            },
            Program::Lambda { domain, body } => Program::Lambda {
                domain: taken(domain),
                body: taken(body),
            },
        }
    }

    /// Whether the variable `index`, counted from outside this program, occurs in it.
    pub fn mentions(&self, index: usize) -> bool {
        match self {
            Program::Variable(k) => *k == index,
            Program::Constant(_) => false,
            Program::Tuple(parts) | Program::Sum(parts) => parts.iter().any(|p| p.mentions(index)),
            Program::Boxed(inside)
            | Program::Lift(inside)
            | Program::Project(inside, _)
            | Program::Get(inside, _)
            | Program::GetAt(inside, _, _)
            | Program::Field {
                content: inside, ..
            }
            | Program::At(_, inside) => inside.mentions(index),
            Program::Apply(function, argument)
            | Program::Ascribe {
                term: function,
                type_of: argument,
            } => function.mentions(index) || argument.mentions(index),
            Program::Define { value, body } => value.mentions(index) || body.mentions(index + 1),
            Program::Lambda { domain, body } => domain.mentions(index) || body.mentions(index + 1),
        }
    }
}

/// Dropping a program takes its parts off one by one onto a list, so a deep program does not
/// drop recursively and overflow the stack.
impl Drop for Program {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        self.take_parts(&mut pending);
        while let Some(mut part) = pending.pop() {
            part.take_parts(&mut pending);
        }
    }
}

/// What a part taken off a program is left with: a shared leaf, so taking allocates nothing.
static TAKEN: LazyLock<Arc<Program>> = LazyLock::new(|| Arc::new(Program::Variable(0)));

impl Program {
    /// Moves the parts this program holds alone into `into`, leaving it shallow.
    fn take_parts(&mut self, into: &mut Vec<Program>) {
        let mut take = |part: &mut Arc<Program>| {
            let taken = std::mem::replace(part, TAKEN.clone());
            if let Ok(alone) = Arc::try_unwrap(taken) {
                into.push(alone);
            }
        };
        match self {
            Program::Variable(_) | Program::Constant(_) => {}
            Program::Tuple(parts) | Program::Sum(parts) => into.append(parts),
            Program::Boxed(inside)
            | Program::Lift(inside)
            | Program::Project(inside, _)
            | Program::Get(inside, _)
            | Program::GetAt(inside, _, _)
            | Program::Field {
                content: inside, ..
            }
            | Program::At(_, inside) => take(inside),
            Program::Apply(first, second)
            | Program::Ascribe {
                term: first,
                type_of: second,
            }
            | Program::Define {
                value: first,
                body: second,
            }
            | Program::Lambda {
                domain: first,
                body: second,
            } => {
                take(first);
                take(second);
            }
        }
    }
}

/// In the spec's notation, a variable as `#index`, a lambda as `(:: domain) => body`.
impl Display for Program {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let list = |parts: &[Program], separator: &str, f: &mut Formatter<'_>| {
            for (position, part) in parts.iter().enumerate() {
                if position > 0 {
                    f.write_str(separator)?;
                }
                write!(f, "({part})")?;
            }
            Ok(())
        };
        match self {
            Program::Variable(index) => write!(f, "#{index}"),
            Program::Constant(term) => write!(f, "{term}"),
            Program::Tuple(parts) if parts.is_empty() => f.write_str("()"),
            Program::Tuple(parts) => list(parts, ", ", f),
            Program::Sum(parts) if parts.is_empty() => f.write_str("!"),
            Program::Sum(parts) => list(parts, " | ", f),
            Program::Boxed(inside) => write!(f, "{{{inside}}}"),
            Program::Lift(inside) => write!(f, "lift ({inside})"),
            Program::Project(inside, position) => write!(f, "({inside}).{position}"),
            Program::Get(inside, name) => write!(f, "({inside}).{name}"),
            Program::GetAt(inside, name, level) => write!(f, "({inside}).{name}@{level}"),
            Program::Field { name, content, .. } => write!(f, "{name}: ({content})"),
            Program::Apply(function, argument) => write!(f, "({function}) ({argument})"),
            Program::Ascribe { term, type_of } => write!(f, "({term}) :: ({type_of})"),
            Program::Define { value, body } => write!(f, "_ = {value}; {body}"),
            Program::Lambda { domain, body } => write!(f, "(:: {domain}) => {body}"),
            Program::At(place, inside) => write!(f, "@{}({inside})", place.0),
        }
    }
}
