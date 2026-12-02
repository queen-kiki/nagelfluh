//! Tuples and projection.

use std::fmt::{self, Formatter};

use super::{
    atom::Nat,
    elim::{Elim, Intro},
    term::{Symbol, Term},
};

#[derive(PartialEq, Clone, Debug)]
pub struct Tup;

impl Symbol for Tup {
    type Children = Vec<Term>;

    fn display(&self, children: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "(")?;
        for (i, c) in children.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{c}")?;
        }
        write!(f, ")")
    }
}

impl Intro for Tup {
    type Args = [Term; 1];

    /// Projection. Fires when the index reduces to a `Nat` within the tuple.
    fn beta(&self, children: &Vec<Term>, [index]: [Term; 1]) -> Result<Term, [Term; 1]> {
        let index = index.whnf();
        let child = index
            .get::<Nat>()
            .and_then(|(Nat(i), _)| usize::try_from(*i).ok())
            .and_then(|i| children.get(i));
        match child {
            Some(child) => Ok(child.clone()),
            None => Err([index]),
        }
    }

    fn display_elim(head: &Term, [index]: &[Term; 1], f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "proj({head}, {index})")
    }
}

/// Tuple projection, with children `(tuple, [index])`.
pub type Project = Elim<Tup>;
