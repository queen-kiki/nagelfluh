//! Programs: terms still to be run (Lean: `Term`). The formers are the closed list of the
//! language, so a program is an enum. Knows data only as constants, and nothing of values.

use std::{
    fmt::{self, Debug, Formatter},
    sync::{Arc, LazyLock},
};

use crate::data::{Data, DataError, Label, Level};

/// Where in a program a finding is: a number chosen by whoever builds the program. The core
/// only hands it back.
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash, PartialOrd, Ord)]
pub struct Place(pub u32);

/// How a program was written, kept for reporting where: equality ignores it, so programs that
/// differ only in it are the same program.
#[derive(Clone, Copy, Debug)]
pub struct Written<T>(pub T);

impl<T> PartialEq for Written<T> {
    fn eq(&self, _: &Self) -> bool {
        true
    }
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
    /// The result for these arguments, all on level 0.
    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError>;
}

/// An operation of a host. Two are equal when they are one instance.
#[derive(Clone)]
pub struct Operator(pub Arc<dyn Operation>);

impl PartialEq for Operator {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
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
    /// `e & T`: the part of `value` that fits `to`. `e :: T` is this with `T` one level down.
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
    /// `of.label`
    Get {
        label: Arc<str>,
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
    /// `μ T. description`: `Variable(0)` in the description is the type itself.
    Recursive(Arc<Program>),
    /// `x = value; body`
    Define {
        value: Arc<Program>,
        body: Arc<Program>,
    },
    /// `(x :: T) => body`, with the domain on the level of `x`.
    Lambda {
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
            Program::Tuple(first, second) | Program::Sum(first, second) => {
                take(first);
                take(second);
            }
            Program::Fit {
                value: first,
                to: second,
            }
            | Program::Define {
                value: first,
                body: second,
            }
            | Program::Lambda {
                domain: first,
                body: second,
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
            | Program::Recursive(inside)
            | Program::At(_, inside) => take(inside),
            Program::Operate { arguments, .. } => {
                into.extend(std::mem::take(arguments).into_iter().map(Arc::new));
            }
        }
    }

    /// The program moved `by` levels: every constant and every operation in it moved. Checking
    /// runs a program one level up (Lean: `Term.shift`).
    pub fn shifted(&self, by: Level) -> Program {
        crate::deep::deep(|| {
            let moved = |program: &Arc<Program>| Arc::new(program.shifted(by));
            match self {
                Program::Variable(index) => Program::Variable(*index),
                Program::Constant(data) => Program::Constant(data.shifted(by)),
                Program::Tuple(first, second) => Program::Tuple(moved(first), moved(second)),
                Program::Sum(first, second) => Program::Sum(moved(first), moved(second)),
                Program::Fit { value, to } => Program::Fit {
                    value: moved(value),
                    to: moved(to),
                },
                Program::Boxed { label, content } => Program::Boxed {
                    label: label.clone(),
                    content: moved(content),
                },
                Program::Unbox { label, of } => Program::Unbox {
                    label: label.clone(),
                    of: moved(of),
                },
                Program::Get { label, of } => Program::Get {
                    label: label.clone(),
                    of: moved(of),
                },
                Program::Project { index, of } => Program::Project {
                    index: *index,
                    of: moved(of),
                },
                Program::Many(of) => Program::Many(moved(of)),
                Program::Moved { by: already, of } => Program::Moved {
                    by: *already,
                    of: moved(of),
                },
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
                Program::Recursive(description) => Program::Recursive(moved(description)),
                Program::Define { value, body } => Program::Define {
                    value: moved(value),
                    body: moved(body),
                },
                Program::Lambda { domain, body } => Program::Lambda {
                    domain: moved(domain),
                    body: moved(body),
                },
                Program::Arrow { from, to } => Program::Arrow {
                    from: moved(from),
                    to: moved(to),
                },
                Program::Apply { function, argument } => Program::Apply {
                    function: moved(function),
                    argument: moved(argument),
                },
                Program::Fold { function, of } => Program::Fold {
                    function: moved(function),
                    of: moved(of),
                },
                Program::At(place, inside) => Program::At(*place, moved(inside)),
            }
        })
    }
}
