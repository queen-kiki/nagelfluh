//! Tuples and projection.

use std::fmt::{self, Formatter};

use super::{
    atom::Int,
    elim::{Elim, Intro},
    term::{Symbol, Term},
};

#[derive(PartialEq, Clone, Debug)]
pub struct Tup;

impl Symbol for Tup {
    type Children = Vec<Term>;

    fn rule(&self, children: Self::Children) -> Result<Term, Self::Children> {

        if children.len() == 1 {
            return Ok(children[0].clone());
        }

        let mut new_children = vec!();

        let mut i = 0;
        for c in children.iter().cloned().map(Term::whnf) {

            if let Some((_,t)) = c.get::<Tup>() {
                new_children.append(&mut t.clone());
                i += 1;
            } else {
                new_children.push(c.clone());
            }
        }
        
        if i > 0 {
            Ok(Term::new(Tup, new_children))
        } else {
            Err(children)
        }
        
    }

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
            .get::<Int>()
            .and_then(|(Int(i), _)| usize::try_from(*i).ok())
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
