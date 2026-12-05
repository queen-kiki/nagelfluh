//! The run type `T*`: as a type, every run of zero or more atoms, each within `T`. It covers a
//! run as a universe does, but by content, not by level; the domain of an argument that is "any
//! number of numbers" is `Num*`. It has no surface spelling. Knows the alternatives view and
//! `within`; no kind of atom.

use std::{
    collections::BTreeSet,
    fmt::{self, Formatter},
};

use crate::kernel::{
    alternatives::{alternatives, within},
    lift::{lift_normal_form, lower_normal_form},
    term::{Symbol, Term},
};

/// The symbol of `T*`; its child is `T`, a normal form.
#[derive(PartialEq, Clone, Debug)]
pub struct Repeated;

impl Symbol for Repeated {
    type Children = Term;

    /// `T*`, with parentheses around a `T` that is not one atom.
    fn display(&self, content: &Term, f: &mut Formatter<'_>) -> fmt::Result {
        match alternatives(content).as_slice() {
            [word] if word.len() == 1 => write!(f, "{content}*"),
            _ => write!(f, "({content})*"),
        }
    }

    /// `lift (T*) = (lift T)*`.
    fn lift(&self, content: &Term) -> Option<Term> {
        Some(repeated(&lift_normal_form(content)))
    }

    fn lower(&self, content: &Term) -> Option<Term> {
        Some(repeated(&lower_normal_form(content)?))
    }

    /// Every atom of the run on its own within `T`.
    fn covers_run(&self, content: &Term, run: &[Term]) -> bool {
        run.iter().all(|atom| within(atom, content))
    }

    /// When every atom of `T` is.
    fn on_level(&self, content: &Term, level: u32) -> bool {
        alternatives(content)
            .iter()
            .flatten()
            .all(|atom| atom.on_level(level))
    }

    fn levels(&self, content: &Term, into: &mut BTreeSet<u32>) {
        for atom in alternatives(content).iter().flatten() {
            atom.levels(into);
        }
    }
}

/// `content*`.
pub fn repeated(content: &Term) -> Term {
    Term::new(Repeated, content.clone())
}
