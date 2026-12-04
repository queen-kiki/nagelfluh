//! Givens: symbols with no rule, standing for what is known only when the program runs. A
//! module declares a given by name, type and stage (`p` and `t` are the module `scene`'s); the
//! lowering adds the signal time of a tabulated signal and the state of a loop. Every given here
//! is one float; a wider one is a tuple of them, one per component.
//! Knows the kernel, not the stages they end up in.

use std::{
    fmt::{self, Formatter},
    ops::Range,
    sync::Arc,
};

use crate::{
    kernel::{Checker, Hint, Symbol, Term, Tup, TypeError, num_type},
    module_types::NamedType,
};

/// What a given stands for. Closed: these are the kinds of input the model has.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Role {
    /// One component of a given computed per pixel, spelled in WGSL by `wgsl` (`p`).
    Pixel {
        name: Arc<str>,
        component: usize,
        width: usize,
        wgsl: Arc<str>,
    },
    /// One component of a given the host supplies per frame (`t`).
    Frame {
        name: Arc<str>,
        component: usize,
        width: usize,
    },
    /// A whole-track value the host supplies (`audio`), of the base type `ty`.
    Track { name: Arc<str>, ty: Arc<str> },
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

/// Component names of a given of two to four components, as in WGSL.
pub const AXES: [&str; 4] = ["x", "y", "z", "w"];

impl Symbol for Given {
    type Children = ();

    fn infer(&self, _: &(), _: &mut Checker) -> Result<Term, TypeError> {
        Ok(match &self.role {
            Role::Track { ty, .. } => Term::new(NamedType { name: ty.clone() }, Vec::new()),
            _ => num_type(1),
        })
    }

    fn span(&self) -> Option<Range<usize>> {
        self.hint.span.clone()
    }

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        match &self.role {
            Role::Pixel {
                name,
                component,
                width,
                ..
            }
            | Role::Frame {
                name,
                component,
                width,
            } => match width {
                1 => write!(f, "{name}"),
                _ => write!(f, "{name}.{}", component_name(*component)),
            },
            Role::Track { name, .. } => write!(f, "{name}"),
            Role::SignalTime => write!(f, "τ"),
            Role::LoopState {
                loop_index,
                component,
            } => write!(f, "s{loop_index}.{component}"),
        }
    }
}

/// `x`, `y`, `z`, `w`, then the index.
pub fn component_name(component: usize) -> String {
    AXES.get(component)
        .map_or(component.to_string(), |a| a.to_string())
}

impl Given {
    pub fn term(role: Role, hint: Hint) -> Term {
        Term::new(Given { role, hint }, ())
    }

    /// A declared given of `width` components: one given, or the tuple of one per component.
    pub fn declared(width: usize, role: impl Fn(usize) -> Role, hint: Hint) -> Term {
        match width {
            1 => Given::term(role(0), hint),
            _ => Term::new(
                Tup,
                (0..width)
                    .map(|c| Given::term(role(c), hint.clone()))
                    .collect(),
            ),
        }
    }
}
