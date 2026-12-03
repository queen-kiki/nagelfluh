//! Functions and application.

use std::fmt::{self, Formatter};

use super::{
    elim::{Elim, Intro},
    term::{Symbol, Term},
};

/// λ. The child is the body.
#[derive(PartialEq, Clone, Debug)]
pub struct Lam;

impl Symbol for Lam {
    type Children = Term;
    const BINDERS: i32 = 1;

    fn display(&self, body: &Term, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "λ. {body}")
    }
}

impl Intro for Lam {
    type Args = [Term; 1];

    /// Beta reduction.
    fn beta(&self, body: &Term, [argument]: [Term; 1]) -> Result<Term, [Term; 1]> {
        Ok(body.clone().replace(argument))
    }

    fn display_elim(head: &Term, [argument]: &[Term; 1], f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "[{head} {argument}]")
    }
}

/// Function application, with children `(function, [argument])`.
pub type Apply = Elim<Lam>;
