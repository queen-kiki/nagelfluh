//! Variables and substitution.

use std::fmt::{self, Formatter};

use super::{
    check::{Checker, TypeError},
    term::{Symbol, Term},
};

/// A variable, as a de Bruijn index: the number of binders between it and its own.
#[derive(PartialEq, Clone, Debug)]
pub struct Param(pub i32);

impl Symbol for Param {
    type Children = ();

    fn infer(&self, _: &(), cx: &mut Checker) -> Result<Term, TypeError> {
        cx.variable_type(self.0)
            .ok_or_else(|| cx.error(format!("variable {} unbound", self.0)))
    }

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl Term {
    /// Applies `f` to the index of every `Param` and the number of binders around it. `None`
    /// keeps the variable.
    fn map_params(self, n_binders: i32, f: &impl Fn(i32, i32) -> Option<Term>) -> Term {
        if let Some((&Param(k), _)) = self.get::<Param>() {
            return f(k, n_binders).unwrap_or(self);
        }
        let n_binders = n_binders + self.binders();
        self.map_children(&mut |c| c.map_params(n_binders, f))
    }

    /// Raises the free variables, for a term that moves under `n_binders_outside` more binders.
    fn shift(self, n_binders_outside: i32) -> Self {
        if n_binders_outside == 0 {
            return self;
        }
        self.map_params(0, &|k, n_binders_in| {
            (k >= n_binders_in).then(|| Term::new(Param(k + n_binders_outside), ()))
        })
    }

    /// Removes the binder around this term: substitutes `replacement` for its variable and
    /// lowers the variables bound further out.
    pub fn replace(self, replacement: Self) -> Self {
        self.map_params(0, &|k, n_binders| {
            if k == n_binders {
                Some(replacement.clone().shift(n_binders))
            } else if k > n_binders {
                Some(Term::new(Param(k - 1), ()))
            } else {
                None
            }
        })
    }
}
