//! Givens: symbols with no rule, standing for what is known only when the program runs.
//! Knows the kernel, not the stages they end up in.

use std::{
    fmt::{self, Formatter},
    ops::Range,
};

use crate::kernel::{Checker, Hint, Symbol, Term, Tup, TypeError, num_type};

/// What a given stands for. Closed: the model has exactly these inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Role {
    /// One component of the position `p`: 0, 1, 2 for x, y, z.
    Position(usize),
    /// The time `t` of the frame, in seconds.
    Time,
    /// The time at which a signal is tabulated, in seconds.
    SignalTime,
    /// One component of the state of a loop that the lowering could not unroll.
    LoopState { loop_index: usize, component: usize },
}

#[derive(Clone, Debug)]
pub struct Given {
    pub role: Role,
    pub hint: Hint,
}

impl PartialEq for Given {
    fn eq(&self, other: &Self) -> bool {
        self.role == other.role
    }
}

const AXES: [&str; 3] = ["x", "y", "z"];

impl Symbol for Given {
    type Children = ();

    /// Every given is one float; `p` is the tuple of three.
    fn infer(&self, _: &(), _: &mut Checker) -> Result<Term, TypeError> {
        Ok(num_type(1))
    }

    fn span(&self) -> Option<Range<usize>> {
        self.hint.span.clone()
    }

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        match self.role {
            Role::Position(axis) => write!(f, "p.{}", AXES[axis]),
            Role::Time => write!(f, "t"),
            Role::SignalTime => write!(f, "τ"),
            Role::LoopState {
                loop_index,
                component,
            } => write!(f, "s{loop_index}.{component}"),
        }
    }
}

impl Given {
    pub fn term(role: Role, hint: Hint) -> Term {
        Term::new(Given { role, hint }, ())
    }

    /// The position as the tuple `(p.x, p.y, p.z)` of three scalar givens.
    pub fn position(hint: Hint) -> Term {
        let axis = |a| Given::term(Role::Position(a), hint.clone());
        Term::new(Tup, (0..AXES.len()).map(axis).collect())
    }
}
