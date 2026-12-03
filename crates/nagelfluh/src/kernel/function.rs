//! Functions and application.

use std::fmt::{self, Formatter};

use super::{
    elim::{Elim, Intro},
    hint::Hint,
    term::{Symbol, Term},
};

/// λ. The child is the body. The hint keeps the name it was written with; the de Bruijn index
/// is what counts, so two λs that differ only in their hints are equal.
#[derive(PartialEq, Clone, Debug, Default)]
pub struct Lam(pub Hint);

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
