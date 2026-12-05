//! Programs (SPEC section 13): terms still to be computed. A program is a variable, a constant
//! normal form, or a former applied to programs. The formers are the closed list of the
//! specification's `Term`, so a program is an enum and not a `Symbol`; the normal-form symbols
//! never hold a program, except the body of a closure. Also `up`, a program one level up,
//! `closed`, the body of a function with what it reads from outside filled in, and places,
//! where findings are reported. Knows normal forms only as constants; evaluating a program is
//! `evaluation.rs`.

use std::{
    collections::BTreeSet,
    fmt::{self, Display, Formatter},
    sync::{Arc, LazyLock},
};

use crate::kernel::{
    lift::{lift_normal_form, lower_normal_form},
    term::Term,
};

/// Where in a program a finding is: an identifier chosen by whoever builds the program (the
/// parser maps it to a span; tests use integers). The kernel only compares and returns it.
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash, PartialOrd, Ord)]
pub struct Place(pub u32);

/// How a program was written, kept for printing it back and for reporting where: equality
/// ignores it, so programs that differ only in it are the same program.
#[derive(Clone, Copy, Debug)]
pub struct Written<T>(pub T);

impl<T> PartialEq for Written<T> {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

/// The names of the variables a body sees, innermost last: the inputs, the names bound around
/// it, then its parameter. The first `fixed` are bound outside every function, so each stands
/// for one value in a whole run.
#[derive(Clone, Debug, Default)]
pub struct Names {
    pub names: Arc<[Arc<str>]>,
    pub fixed: usize,
}

impl Names {
    /// The name of the variable `outside` around the lambda these are the names of, counted
    /// from the innermost, when it is bound outside every function.
    fn fixed_name(&self, outside: usize) -> Option<Arc<str>> {
        let at = self.names.len().checked_sub(2 + outside)?;
        (at < self.fixed).then(|| self.names[at].clone())
    }
}

/// The names a body sees, kept for printing it.
pub type Scope = Written<Names>;

/// A program. Variables are de Bruijn indices: `Variable(0)` is the parameter of the nearest
/// enclosing lambda, or the innermost value of the environment outside every lambda.
#[derive(PartialEq, Clone, Debug)]
pub enum Program {
    Variable(usize),
    /// A normal form.
    Constant(Term),
    /// The value of a variable from outside a function, filled in when the function was made
    /// (`closed`). `name` is the variable's when it stands for one value in a whole run, so
    /// that the function prints with the name, not the value.
    Captured {
        value: Term,
        name: Written<Option<Arc<str>>>,
    },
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
    /// `x = value; body`: `body` with `Variable(0)` bound to the value directly, not a function
    /// applied, so a value `!` does not make the body `!`.
    Define {
        value: Arc<Program>,
        body: Arc<Program>,
        name: Written<Arc<str>>,
    },
    /// `(x :: domain) => body`; `domain` is outside the binder, `body` inside, seeing `scope`.
    Lambda {
        domain: Arc<Program>,
        body: Arc<Program>,
        scope: Scope,
    },
    /// `program`, written at `place`: what is found while evaluating it, outside any nearer
    /// place and outside the bodies of the functions it applies, is reported there. The place
    /// is `Written`: functions written alike in two places are one function.
    At(Written<Place>, Arc<Program>),
}

impl Program {
    /// `(x :: domain) => body`, its names not known.
    pub fn lambda(domain: Program, body: Program) -> Program {
        Program::lambda_in(Written(Names::default()), domain, body)
    }

    /// `(x :: domain) => body`, its body seeing the names `scope`.
    pub fn lambda_in(scope: Scope, domain: Program, body: Program) -> Program {
        Program::Lambda {
            domain: Arc::new(domain),
            body: Arc::new(body),
            scope,
        }
    }

    /// `name = value; body`.
    pub fn define(name: &str, value: Program, body: Program) -> Program {
        Program::Define {
            value: Arc::new(value),
            body: Arc::new(body),
            name: Written(name.into()),
        }
    }

    /// `program` at `place`.
    pub fn at(place: u32, program: Program) -> Program {
        Program::At(Written(Place(place)), Arc::new(program))
    }

    /// `function argument`.
    pub fn apply(function: Program, argument: Program) -> Program {
        Program::Apply(Arc::new(function), Arc::new(argument))
    }

    /// `up program` (SPEC section 13, `Term.up`): every constant lifted, captured values too,
    /// every lambda domain lifted by lifting the program that computes it, the fixed levels of a
    /// label and of a lookup by level one up, nothing else changed.
    pub fn up(&self) -> Program {
        crate::kernel::eval::deep(|| self.raised())
    }

    fn raised(&self) -> Program {
        let up = |p: &Arc<Program>| Arc::new(p.up());
        match self {
            Program::Variable(index) => Program::Variable(*index),
            Program::Constant(term) => Program::Constant(lift_normal_form(term)),
            Program::Captured { value, name } => Program::Captured {
                value: lift_normal_form(value),
                name: name.clone(),
            },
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
            Program::Define { value, body, name } => Program::Define {
                value: up(value),
                body: up(body),
                name: name.clone(),
            },
            Program::Lambda {
                domain,
                body,
                scope,
            } => Program::Lambda {
                domain: up(domain),
                body: up(body),
                scope: scope.clone(),
            },
            Program::At(place, inside) => Program::At(*place, up(inside)),
        }
    }

    /// `up` undone: every constant lowered, captured values too, every lambda domain lowered by
    /// lowering the program that computes it, the fixed levels of a label and of a lookup by
    /// level one down. `None` where a part has nothing one level down.
    pub fn down(&self) -> Option<Program> {
        crate::kernel::eval::deep(|| self.lowered())
    }

    fn lowered(&self) -> Option<Program> {
        let down = |p: &Arc<Program>| p.down().map(Arc::new);
        let all = |parts: &[Program]| parts.iter().map(Program::down).collect::<Option<Vec<_>>>();
        Some(match self {
            Program::Variable(index) => Program::Variable(*index),
            Program::Constant(term) => Program::Constant(lower_normal_form(term)?),
            Program::Captured { value, name } => Program::Captured {
                value: lower_normal_form(value)?,
                name: name.clone(),
            },
            Program::Tuple(parts) => Program::Tuple(all(parts)?),
            Program::Sum(parts) => Program::Sum(all(parts)?),
            Program::Boxed(inside) => Program::Boxed(down(inside)?),
            Program::Lift(inside) => Program::Lift(down(inside)?),
            Program::Project(inside, position) => Program::Project(down(inside)?, *position),
            Program::Get(inside, name) => Program::Get(down(inside)?, name.clone()),
            Program::GetAt(inside, name, level) => {
                Program::GetAt(down(inside)?, name.clone(), level.checked_sub(1)?)
            }
            Program::Field {
                name,
                content,
                unlevelled,
            } => Program::Field {
                name: name.clone(),
                content: down(content)?,
                unlevelled: unlevelled.checked_sub(1)?,
            },
            Program::Apply(function, argument) => Program::Apply(down(function)?, down(argument)?),
            Program::Define { value, body, name } => Program::Define {
                value: down(value)?,
                body: down(body)?,
                name: name.clone(),
            },
            Program::Lambda {
                domain,
                body,
                scope,
            } => Program::Lambda {
                domain: down(domain)?,
                body: down(body)?,
                scope: scope.clone(),
            },
            Program::At(place, inside) => Program::At(*place, down(inside)?),
        })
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
            Program::Variable(_) | Program::Constant(_) | Program::Captured { .. } => self.clone(),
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
            Program::Define { value, body, name } => Program::Define {
                value: taken(value),
                body: taken(body),
                name: name.clone(),
            },
            Program::Lambda {
                domain,
                body,
                scope,
            } => Program::Lambda {
                domain: taken(domain),
                body: taken(body),
                scope: scope.clone(),
            },
        }
    }

    /// The places of this program whose value is known without its free variables, the inputs,
    /// and without the parameter of any function around them: where a run that knows no input
    /// gives the value itself. Also whether the whole program's value is.
    pub fn places_without_inputs(&self) -> (bool, BTreeSet<Place>) {
        let mut places = BTreeSet::new();
        let mentioned = self.mentioned(&mut Vec::new(), &mut places);
        (mentioned.is_empty(), places)
    }

    /// The variables this program depends on that are not known, by index from outside it;
    /// `known` says of each variable bound around it, innermost last, whether its value is.
    /// Adds the places of it that depend on none to `places`.
    fn mentioned(&self, known: &mut Vec<bool>, places: &mut BTreeSet<Place>) -> BTreeSet<usize> {
        crate::kernel::eval::deep(|| self.depends_on(known, places))
    }

    fn depends_on(&self, known: &mut Vec<bool>, places: &mut BTreeSet<Place>) -> BTreeSet<usize> {
        let unknown = |index: &usize, known: &[bool]| {
            known
                .len()
                .checked_sub(1 + index)
                .is_none_or(|at| !known[at])
        };
        let all = |parts: &mut dyn Iterator<Item = BTreeSet<usize>>| parts.flatten().collect();
        let inside = |body: BTreeSet<usize>| -> BTreeSet<usize> {
            body.into_iter()
                .filter_map(|index| index.checked_sub(1))
                .collect()
        };
        match self {
            Program::Variable(index) => match unknown(index, known) {
                true => BTreeSet::from([*index]),
                false => BTreeSet::new(),
            },
            Program::Constant(_) | Program::Captured { .. } => BTreeSet::new(),
            Program::Tuple(parts) | Program::Sum(parts) => {
                all(&mut parts.iter().map(|p| p.mentioned(known, places)))
            }
            Program::Boxed(inside)
            | Program::Lift(inside)
            | Program::Project(inside, _)
            | Program::Get(inside, _)
            | Program::GetAt(inside, _, _)
            | Program::Field {
                content: inside, ..
            } => inside.mentioned(known, places),
            Program::Apply(function, argument) => {
                let function = function.mentioned(known, places);
                all(&mut [function, argument.mentioned(known, places)].into_iter())
            }
            Program::Define { value, body, .. } => {
                let value = value.mentioned(known, places);
                known.push(value.is_empty());
                let body = body.mentioned(known, places);
                known.pop();
                let defined = body.contains(&0);
                let outside = inside(body);
                match defined {
                    true => all(&mut [value, outside].into_iter()),
                    false => outside,
                }
            }
            Program::Lambda { domain, body, .. } => {
                let domain = domain.mentioned(known, places);
                known.push(false);
                let body = body.mentioned(known, places);
                known.pop();
                all(&mut [domain, inside(body)].into_iter())
            }
            Program::At(Written(place), inside) => {
                let mentioned = inside.mentioned(known, places);
                if mentioned.is_empty() {
                    places.insert(*place);
                }
                mentioned
            }
        }
    }

    /// Whether the variable `index`, counted from outside this program, occurs in it.
    pub fn mentions(&self, index: usize) -> bool {
        crate::kernel::eval::deep(|| self.occurs(index))
    }

    fn occurs(&self, index: usize) -> bool {
        match self {
            Program::Variable(k) => *k == index,
            Program::Constant(_) | Program::Captured { .. } => false,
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
            Program::Apply(function, argument) => {
                function.mentions(index) || argument.mentions(index)
            }
            Program::Define { value, body, .. } => {
                value.mentions(index) || body.mentions(index + 1)
            }
            Program::Lambda { domain, body, .. } => {
                domain.mentions(index) || body.mentions(index + 1)
            }
        }
    }

    /// This program, the body of a function made with `environment` around it, with each
    /// variable of the environment it reads filled in (`Captured`), named after `scope`, the
    /// lambda's names. It then reads only its parameter and what it binds itself, wherever the
    /// function goes: two functions written alike that read equal values are equal, whatever
    /// else was around them. `None` when it reads nothing of the environment.
    pub fn closed(&self, environment: &[Term], scope: &Names) -> Option<Program> {
        Closing { environment, scope }.program(self, 0)
    }
}

/// What `Program::closed` fills in: the environment around a lambda and the lambda's names.
struct Closing<'a> {
    environment: &'a [Term],
    scope: &'a Names,
}

impl Closing<'_> {
    /// `program`, under `depth` binders inside the body, closed; `None` when it is unchanged.
    fn program(&self, program: &Program, depth: usize) -> Option<Program> {
        crate::kernel::eval::deep(|| match program {
            Program::Variable(index) if *index > depth => {
                let outside = index - depth - 1;
                let at = self.environment.len().checked_sub(1 + outside)?;
                Some(Program::Captured {
                    value: self.environment[at].clone(),
                    name: Written(self.scope.fixed_name(outside)),
                })
            }
            Program::Variable(_) | Program::Constant(_) | Program::Captured { .. } => None,
            Program::Tuple(parts) => self.parts(parts, depth).map(Program::Tuple),
            Program::Sum(parts) => self.parts(parts, depth).map(Program::Sum),
            Program::Boxed(inside) => Some(Program::Boxed(self.part(inside, depth)?)),
            Program::Lift(inside) => Some(Program::Lift(self.part(inside, depth)?)),
            Program::Project(inside, position) => {
                Some(Program::Project(self.part(inside, depth)?, *position))
            }
            Program::Get(inside, name) => {
                Some(Program::Get(self.part(inside, depth)?, name.clone()))
            }
            Program::GetAt(inside, name, level) => Some(Program::GetAt(
                self.part(inside, depth)?,
                name.clone(),
                *level,
            )),
            Program::Field {
                name,
                content,
                unlevelled,
            } => Some(Program::Field {
                name: name.clone(),
                content: self.part(content, depth)?,
                unlevelled: *unlevelled,
            }),
            Program::Apply(function, argument) => {
                let (function, argument) = self.both((function, depth), (argument, depth))?;
                Some(Program::Apply(function, argument))
            }
            Program::Define { value, body, name } => {
                let (value, body) = self.both((value, depth), (body, depth + 1))?;
                Some(Program::Define {
                    value,
                    body,
                    name: name.clone(),
                })
            }
            Program::Lambda {
                domain,
                body,
                scope,
            } => {
                let (domain, body) = self.both((domain, depth), (body, depth + 1))?;
                Some(Program::Lambda {
                    domain,
                    body,
                    scope: scope.clone(),
                })
            }
            Program::At(place, inside) => Some(Program::At(*place, self.part(inside, depth)?)),
        })
    }

    fn part(&self, part: &Arc<Program>, depth: usize) -> Option<Arc<Program>> {
        self.program(part, depth).map(Arc::new)
    }

    /// Both parts, the one unchanged shared; `None` when neither changes.
    fn both(
        &self,
        (first, first_depth): (&Arc<Program>, usize),
        (second, second_depth): (&Arc<Program>, usize),
    ) -> Option<(Arc<Program>, Arc<Program>)> {
        match (
            self.part(first, first_depth),
            self.part(second, second_depth),
        ) {
            (None, None) => None,
            (one, two) => Some((
                one.unwrap_or_else(|| first.clone()),
                two.unwrap_or_else(|| second.clone()),
            )),
        }
    }

    /// The parts, each closed or as it was; `None` when none changes.
    fn parts(&self, parts: &[Program], depth: usize) -> Option<Vec<Program>> {
        let closed: Vec<Option<Program>> = parts.iter().map(|p| self.program(p, depth)).collect();
        if closed.iter().all(Option::is_none) {
            return None;
        }
        let kept = parts.iter().zip(closed);
        Some(
            kept.map(|(part, closed)| closed.unwrap_or_else(|| part.clone()))
                .collect(),
        )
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
            Program::Variable(_) | Program::Constant(_) | Program::Captured { .. } => {}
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
            | Program::Define {
                value: first,
                body: second,
                ..
            }
            | Program::Lambda {
                domain: first,
                body: second,
                ..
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
            Program::Constant(term) | Program::Captured { value: term, .. } => write!(f, "{term}"),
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
            Program::Define { value, body, name } => write!(f, "{} = {value}; {body}", name.0),
            Program::Lambda { domain, body, .. } => write!(f, "(:: {domain}) => {body}"),
            Program::At(Written(place), inside) => write!(f, "@{}({inside})", place.0),
        }
    }
}
