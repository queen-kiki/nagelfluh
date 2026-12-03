//! Natural numbers: the type `Nat`, its literals (`Int`, in `atom.rs`) and `+`, `*` on them (the
//! builtins, which keep `Nat` when every argument is a `Nat`). The recursor is `iterate`
//! (`crate::iterate`), non-dependent: `iterate n f z` applies `f` `n` times.
//!
//! | rule | |
//! |---|---|
//! | formation | `Nat : Type` |
//! | introduction | `0, 1, 2, .. : Nat` |
//! | elimination | `n : Nat`, `f : A -> A`, `z : A` ⊢ `iterate n f z : A` |
//! | computation | `iterate 0 f z ↦ z`, `iterate (k + 1) f z ↦ iterate k f (f z)` |

use std::fmt::{self, Formatter};

use super::{
    check::{Checker, TypeError},
    term::{Symbol, Term},
    universe::type_sort,
};

#[derive(PartialEq, Clone, Debug)]
pub struct NatType;

impl Symbol for NatType {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "Nat")
    }

    fn infer(&self, _: &(), _: &mut Checker) -> Result<Term, TypeError> {
        Ok(type_sort())
    }
}

pub fn nat_type() -> Term {
    Term::new(NatType, ())
}
