//! The run type `T*`: as a type, every run of zero or more atoms, each within `T`. It covers a
//! run as a universe does, but by content, not by level; the domain of an argument that is "any
//! number of numbers" is `Num*`. Written `T*`, which applies the function `many`. Knows the
//! alternatives view and `within`; no kind of atom.

use std::{
    collections::BTreeSet,
    fmt::{self, Formatter},
};

use crate::kernel::{
    alternatives::{alternatives, within},
    atom::{Atom, atom_any, atom_at},
    lift::{lift_normal_form, lower_normal_form},
    term::{Symbol, Term},
};

/// The symbol of `T*`; its child is `T`, a normal form.
#[derive(PartialEq, Clone, Debug)]
pub struct Repeated;

impl Symbol for Repeated {
    type Children = Term;

    /// `T*`, with `Atom*` printed as `Any`.
    fn display(&self, content: &Term, f: &mut Formatter<'_>) -> fmt::Result {
        if content
            .get::<Atom>()
            .is_some_and(|(atom, ())| atom.level.is_none())
        {
            return f.write_str("Any");
        }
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

    /// Every atom of the run on its own within `T`. A run type `S*` in the run stands for runs
    /// of atoms of `S`, so it is covered also when `S` is within `T`: `S*` within `T*`.
    fn covers_run(&self, content: &Term, run: &[Term]) -> bool {
        run.iter().all(|atom| {
            within(atom, content)
                || atom
                    .get::<Repeated>()
                    .is_some_and(|(Repeated, inner)| within(inner, content))
        })
    }

    fn run_content(&self, content: &Term) -> Option<Term> {
        Some(content.clone())
    }

    /// `Atom@n*` is the universe of the atoms on level `n`.
    fn universe_level(&self, content: &Term) -> Option<u32> {
        let (atom, ()) = content.get::<Atom>()?;
        atom.level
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

/// `Any`: `Atom*`, every run of atoms on any level.
pub fn anything() -> Term {
    repeated(&atom_any())
}

/// `Atom@(index + 1)*`, every run of atoms on level `index + 1`: the universe of the values on
/// level `index`.
pub fn univ(index: u32) -> Term {
    repeated(&atom_at(index + 1))
}

/// The `many` function atom: `many T` is `T*`.
#[derive(PartialEq, Clone, Debug)]
pub struct Many;

impl Symbol for Many {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("many")
    }
}

/// `many`, as a function atom.
pub fn many_fn() -> Term {
    Term::new(Many, ())
}
