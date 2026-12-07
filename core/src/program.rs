//! Programs: terms still to be run [22.1]. The formers are the closed list of the language, so
//! a program is an enum. Knows data only as constants, and nothing of values. Over 300 lines:
//! the formers, and one arm per former in each walk over them.

use std::{
    fmt::{self, Debug, Formatter},
    hash::{Hash, Hasher},
    sync::{Arc, LazyLock},
};

use crate::data::{Data, DataError, Label, LabelName, Level, Seal};

/// Where in a program a finding is: a number chosen by whoever builds the program. The core
/// only hands it back.
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash, PartialOrd, Ord)]
pub struct Place(pub u32);

/// How a program was written, kept for reporting where: equality ignores it, so programs that
/// differ only in it are the same program.
#[derive(Clone, Copy, Debug, Default)]
pub struct Written<T>(pub T);

impl<T> PartialEq for Written<T> {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

/// Nothing: equality ignores how a program was written, so its hash does too.
impl<T> Hash for Written<T> {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

/// What a part of a program is replaced by while the program is dropped.
static LEAF: LazyLock<Arc<Program>> = LazyLock::new(|| Arc::new(Program::Variable(0)));

impl Drop for Program {
    /// Part by part, so that a deep program does not overflow the stack.
    fn drop(&mut self) {
        let mut waiting = Vec::new();
        self.take_parts(&mut waiting);
        while let Some(part) = waiting.pop() {
            if let Some(mut program) = Arc::into_inner(part) {
                program.take_parts(&mut waiting);
            }
        }
    }
}

/// An operation on data that a host adds, such as `+`. Bigger arguments give a bigger result.
pub trait Operation: Debug + Send + Sync {
    /// What the operation is called, for whoever writes a program out.
    fn name(&self) -> &str;

    /// The result for these arguments, all on level 0.
    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError>;

    /// Whether the operation has a result for every combination of these arguments, all on
    /// level 0. Where it has none the arguments are dropped, and the run says so.
    fn takes_all(&self, _arguments: &[Data]) -> Result<bool, DataError> {
        Ok(true)
    }
}

/// An operation of a host. Two are equal when they are one instance.
#[derive(Clone)]
pub struct Operator(pub Arc<dyn Operation>);

impl PartialEq for Operator {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

/// By the operation's name: one instance has one name.
impl Hash for Operator {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.name().hash(state);
    }
}

impl Debug for Operator {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// A program. Variables are counted from the nearest binder: `Variable(0)` is the parameter of
/// the nearest lambda, the value of the nearest definition, or the nearest recursive type.
#[derive(PartialEq, Clone, Debug)]
pub enum Program {
    Variable(usize),
    /// Data known exactly: a name, a number, a type.
    Constant(Data),
    /// `a, b`
    Tuple(Arc<Program>, Arc<Program>),
    /// `a | b`
    Sum(Arc<Program>, Arc<Program>),
    /// `a & b`: what both hold [1.8]. A function met with a function type is the function
    /// restricted to it [14.12]. Nothing is dropped: a meet asks, it does not claim.
    Meet(Arc<Program>, Arc<Program>),
    /// `e :: T`, with `to` on the level of `value`: the part of `value` that fits `to`
    /// [24.7]. What does not fit is dropped [25.4].
    Fit {
        value: Arc<Program>,
        to: Arc<Program>,
    },
    /// `{content}`, or `label: content`
    Boxed {
        label: Label,
        content: Arc<Program>,
    },
    /// What the box `of` holds, when it is one box labelled `label`.
    Unbox {
        label: Label,
        of: Arc<Program>,
    },
    /// `of.label`, or what the boxes under a seal hold
    Get {
        label: LabelName,
        of: Arc<Program>,
    },
    /// `of.index`
    Project {
        index: usize,
        of: Arc<Program>,
    },
    /// `T*`
    Many(Arc<Program>),
    /// `of` moved `by` levels: `lift e` is one level up.
    Moved {
        by: Level,
        of: Arc<Program>,
    },
    /// An operation of the host on data, written on level `level`.
    Operate {
        operator: Operator,
        level: Level,
        arguments: Vec<Program>,
    },
    /// `μ T. description`: `Variable(0)` in the description is the type itself [16.1].
    Recursive {
        name: Written<Arc<str>>,
        description: Arc<Program>,
    },
    /// `x = value; body`
    Define {
        name: Written<Arc<str>>,
        value: Arc<Program>,
        body: Arc<Program>,
    },
    /// `(x :: T) => body`, with the domain on the level of `x`.
    Lambda {
        parameter: Written<Arc<str>>,
        domain: Arc<Program>,
        body: Arc<Program>,
    },
    /// `A -> B`
    Arrow {
        from: Arc<Program>,
        to: Arc<Program>,
    },
    Apply {
        function: Arc<Program>,
        argument: Arc<Program>,
    },
    /// `fold function of`: every box of `of`, innermost first, replaced by what the function
    /// gives for it.
    Fold {
        function: Arc<Program>,
        of: Arc<Program>,
    },
    /// `inside`, written at a place.
    At(Written<Place>, Arc<Program>),
}

impl Program {
    /// The parts of the program that are programs, taken out and replaced by a leaf.
    fn take_parts(&mut self, into: &mut Vec<Arc<Program>>) {
        let mut take = |part: &mut Arc<Program>| into.push(std::mem::replace(part, LEAF.clone()));
        match self {
            Program::Variable(_) | Program::Constant(_) => {}
            Program::Tuple(first, second)
            | Program::Sum(first, second)
            | Program::Meet(first, second)
            | Program::Fit {
                value: first,
                to: second,
            }
            | Program::Define {
                value: first,
                body: second,
                ..
            }
            | Program::Lambda {
                domain: first,
                body: second,
                ..
            }
            | Program::Arrow {
                from: first,
                to: second,
            }
            | Program::Apply {
                function: first,
                argument: second,
            }
            | Program::Fold {
                function: first,
                of: second,
            } => {
                take(first);
                take(second);
            }
            Program::Boxed {
                content: inside, ..
            }
            | Program::Unbox { of: inside, .. }
            | Program::Get { of: inside, .. }
            | Program::Project { of: inside, .. }
            | Program::Many(inside)
            | Program::Moved { of: inside, .. }
            | Program::Recursive {
                description: inside,
                ..
            }
            | Program::At(_, inside) => take(inside),
            Program::Operate { arguments, .. } => {
                into.extend(std::mem::take(arguments).into_iter().map(Arc::new));
            }
        }
    }

    /// The same former around each part as `part` gives it. Over 60 lines: one arm per former.
    fn rebuilt(&self, part: &impl Fn(&Program) -> Program) -> Program {
        let of = |program: &Arc<Program>| Arc::new(part(program));
        match self {
            Program::Variable(index) => Program::Variable(*index),
            Program::Constant(data) => Program::Constant(data.clone()),
            Program::Tuple(first, second) => Program::Tuple(of(first), of(second)),
            Program::Sum(first, second) => Program::Sum(of(first), of(second)),
            Program::Meet(first, second) => Program::Meet(of(first), of(second)),
            Program::Fit { value, to } => Program::Fit {
                value: of(value),
                to: of(to),
            },
            Program::Boxed { label, content } => Program::Boxed {
                label: label.clone(),
                content: of(content),
            },
            Program::Unbox { label, of: inside } => Program::Unbox {
                label: label.clone(),
                of: of(inside),
            },
            Program::Get { label, of: inside } => Program::Get {
                label: label.clone(),
                of: of(inside),
            },
            Program::Project { index, of: inside } => Program::Project {
                index: *index,
                of: of(inside),
            },
            Program::Many(inside) => Program::Many(of(inside)),
            Program::Moved { by, of: inside } => Program::Moved {
                by: *by,
                of: of(inside),
            },
            Program::Operate {
                operator,
                level,
                arguments,
            } => Program::Operate {
                operator: operator.clone(),
                level: *level,
                arguments: arguments.iter().map(part).collect(),
            },
            Program::Recursive { name, description } => Program::Recursive {
                name: name.clone(),
                description: of(description),
            },
            Program::Define { name, value, body } => Program::Define {
                name: name.clone(),
                value: of(value),
                body: of(body),
            },
            Program::Lambda {
                parameter,
                domain,
                body,
            } => Program::Lambda {
                parameter: parameter.clone(),
                domain: of(domain),
                body: of(body),
            },
            Program::Arrow { from, to } => Program::Arrow {
                from: of(from),
                to: of(to),
            },
            Program::Apply { function, argument } => Program::Apply {
                function: of(function),
                argument: of(argument),
            },
            Program::Fold {
                function,
                of: inside,
            } => Program::Fold {
                function: of(function),
                of: of(inside),
            },
            Program::At(place, inside) => Program::At(*place, of(inside)),
        }
    }

    /// The program moved `by` levels: every constant and every operation in it moved [22.10].
    /// Checking runs a program one level up [28.6].
    pub fn shifted(&self, by: Level) -> Program {
        crate::deep::deep(|| match self {
            Program::Constant(data) => Program::Constant(data.shifted(by)),
            Program::Operate {
                operator,
                level,
                arguments,
            } => Program::Operate {
                operator: operator.clone(),
                level: level + by,
                arguments: arguments
                    .iter()
                    .map(|argument| argument.shifted(by))
                    .collect(),
            },
            other => other.rebuilt(&|part| part.shifted(by)),
        })
    }

    /// The variables the program reads from outside it, counted from its outside, each once
    /// and in order.
    pub fn free_variables(&self) -> std::collections::BTreeSet<usize> {
        let mut found = std::collections::BTreeSet::new();
        self.free_under(0, &mut found);
        found
    }

    /// The variables bound `binders` or more binders out, counted from there, into `found`.
    fn free_under(&self, binders: usize, found: &mut std::collections::BTreeSet<usize>) {
        crate::deep::deep(|| match self {
            Program::Variable(index) => {
                if *index >= binders {
                    found.insert(index - binders);
                }
            }
            Program::Recursive { description, .. } => description.free_under(binders + 1, found),
            Program::Define { value, body, .. } => {
                value.free_under(binders, found);
                body.free_under(binders + 1, found);
            }
            Program::Lambda { domain, body, .. } => {
                domain.free_under(binders, found);
                body.free_under(binders + 1, found);
            }
            // The other formers bind nothing: each part is read under the same binders.
            other => {
                let parts = std::cell::RefCell::new(std::mem::take(found));
                other.rebuilt(&|part| {
                    part.free_under(binders, &mut parts.borrow_mut());
                    Program::Variable(0)
                });
                *found = parts.into_inner();
            }
        })
    }

    /// The program with every variable bound `from` or more binders out bound `by` further
    /// out: room for `by` new binders around it, inside the nearest `from`.
    pub fn raised(&self, from: usize, by: usize) -> Program {
        let raised = |part: &Arc<Program>, from| Arc::new(part.raised(from, by));
        crate::deep::deep(|| match self {
            Program::Variable(index) if *index >= from => Program::Variable(index + by),
            Program::Recursive { name, description } => Program::Recursive {
                name: name.clone(),
                description: raised(description, from + 1),
            },
            Program::Define { name, value, body } => Program::Define {
                name: name.clone(),
                value: raised(value, from),
                body: raised(body, from + 1),
            },
            Program::Lambda {
                parameter,
                domain,
                body,
            } => Program::Lambda {
                parameter: parameter.clone(),
                domain: raised(domain, from),
                body: raised(body, from + 1),
            },
            other => other.rebuilt(&|part| part.raised(from, by)),
        })
    }

    /// The program without its places: what it finds is then found at the place around it.
    pub fn without_places(&self) -> Program {
        crate::deep::deep(|| match self {
            Program::At(_, inside) => inside.without_places(),
            other => other.rebuilt(&|part| part.without_places()),
        })
    }

    /// The program with every box and every reading under the seal `from` under `to` instead.
    pub fn resealed(&self, from: &Seal, to: &Seal) -> Program {
        let swapped = |label: &LabelName| match label {
            LabelName::Sealed(seal) if seal == from => LabelName::Sealed(to.clone()),
            other => other.clone(),
        };
        crate::deep::deep(|| match self {
            Program::Boxed {
                label: Some(label),
                content,
            } => Program::Boxed {
                label: Some(swapped(label)),
                content: Arc::new(content.resealed(from, to)),
            },
            Program::Unbox {
                label: Some(label),
                of,
            } => Program::Unbox {
                label: Some(swapped(label)),
                of: Arc::new(of.resealed(from, to)),
            },
            Program::Get { label, of } => Program::Get {
                label: swapped(label),
                of: Arc::new(of.resealed(from, to)),
            },
            other => other.rebuilt(&|part| part.resealed(from, to)),
        })
    }
}

/// What equality compares: the formers and what they hold, not how the program was written.
/// Over 60 lines: one arm per former.
impl Hash for Program {
    fn hash<H: Hasher>(&self, state: &mut H) {
        crate::deep::deep(|| {
            std::mem::discriminant(self).hash(state);
            match self {
                Program::Variable(index) => index.hash(state),
                Program::Constant(data) => data.hash(state),
                Program::Tuple(first, second)
                | Program::Sum(first, second)
                | Program::Meet(first, second)
                | Program::Fit {
                    value: first,
                    to: second,
                }
                | Program::Define {
                    value: first,
                    body: second,
                    ..
                }
                | Program::Lambda {
                    domain: first,
                    body: second,
                    ..
                }
                | Program::Arrow {
                    from: first,
                    to: second,
                }
                | Program::Apply {
                    function: first,
                    argument: second,
                }
                | Program::Fold {
                    function: first,
                    of: second,
                } => {
                    first.hash(state);
                    second.hash(state);
                }
                Program::Boxed { label, content } => {
                    label.hash(state);
                    content.hash(state);
                }
                Program::Unbox { label, of } => {
                    label.hash(state);
                    of.hash(state);
                }
                Program::Get { label, of } => {
                    label.hash(state);
                    of.hash(state);
                }
                Program::Project { index, of } => {
                    index.hash(state);
                    of.hash(state);
                }
                Program::Moved { by, of } => {
                    by.hash(state);
                    of.hash(state);
                }
                Program::Operate {
                    operator,
                    level,
                    arguments,
                } => {
                    operator.hash(state);
                    level.hash(state);
                    arguments.hash(state);
                }
                Program::Many(inside)
                | Program::Recursive {
                    description: inside,
                    ..
                }
                | Program::At(_, inside) => inside.hash(state),
            }
        })
    }
}
