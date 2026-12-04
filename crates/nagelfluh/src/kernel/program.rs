//! Programs (SPEC section 13): terms still to be computed. A program is a variable, a constant
//! normal form, or a former applied to programs. The formers are the closed list of the
//! specification's `Term`, so a program is an enum and not a `Symbol`; the normal-form symbols
//! never hold a program, except the body of a closure. Also `up`, a program one level up, and
//! places, where findings are reported. Knows normal forms only as constants; evaluating a
//! program is `evaluation.rs`.

use std::{
    fmt::{self, Display, Formatter},
    sync::Arc,
};

use super::{lift::lift_normal_form, term::Term};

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
    Apply(Arc<Program>, Arc<Program>),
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
    /// lifted by lifting the program that computes it, nothing else changed.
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
            Program::Apply(function, argument) => Program::Apply(up(function), up(argument)),
            Program::Lambda { domain, body } => Program::Lambda {
                domain: up(domain),
                body: up(body),
            },
            Program::At(place, inside) => Program::At(*place, up(inside)),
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
            | Program::At(_, inside) => inside.mentions(index),
            Program::Apply(function, argument) => {
                function.mentions(index) || argument.mentions(index)
            }
            Program::Lambda { domain, body } => domain.mentions(index) || body.mentions(index + 1),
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
            Program::Apply(function, argument) => write!(f, "({function}) ({argument})"),
            Program::Lambda { domain, body } => write!(f, "(:: {domain}) => {body}"),
            Program::At(place, inside) => write!(f, "@{}({inside})", place.0),
        }
    }
}
