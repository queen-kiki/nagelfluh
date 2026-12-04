//! The universes: `Type`, the type of the types of values, and `Kind`, the type of `Type` and of
//! type families such as `Num : Nat -> Type`. `Kind` has no type: it is the top, so there is no
//! `Type : Type`.
//!
//! | rule | |
//! |---|---|
//! | axiom | `Type : Kind` |
//! | Π over values | `(Type, Type) ↦ Type`: functions between values are values |
//! | Π into types | `(Type, Kind) ↦ Kind`: `Nat -> Type` is a kind |
//! | Π over types | `(Kind, Kind) ↦ Kind`: `Type -> Type` is a kind |
//!
//! There is no `(Kind, Type)`: a value cannot take a type as argument, so there is no
//! polymorphism over types and no paradox.

use std::fmt::{self, Formatter};

use super::{
    check::{Checker, TypeError},
    term::{Symbol, Term},
};

#[derive(PartialEq, Clone, Debug)]
pub struct TypeSort;

impl Symbol for TypeSort {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "Type")
    }

    fn infer(&self, _: &(), _: &mut Checker) -> Result<Term, TypeError> {
        Ok(Term::new(KindSort, ()))
    }
}

/// The top universe. Has no type.
#[derive(PartialEq, Clone, Debug)]
pub struct KindSort;

impl Symbol for KindSort {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "Kind")
    }

    fn infer(&self, _: &(), cx: &mut Checker) -> Result<Term, TypeError> {
        Err(cx.error("Kind has no type".into()))
    }
}

pub fn type_sort() -> Term {
    Term::new(TypeSort, ())
}

/// The universe of `Π A. B` from those of `A` and `B`, by the table above.
pub fn pi_sort(domain: &Term, codomain: &Term) -> Option<Term> {
    let is_type = |t: &Term| t.get::<TypeSort>().is_some();
    let is_kind = |t: &Term| t.get::<KindSort>().is_some();
    match (
        is_type(domain),
        is_kind(domain),
        is_type(codomain),
        is_kind(codomain),
    ) {
        (true, _, true, _) => Some(type_sort()),
        (true, _, _, true) | (_, true, _, true) => Some(Term::new(KindSort, ())),
        _ => None,
    }
}

/// Checks that `term` is a type: its type is `Type`.
pub fn check_type(term: &Term, cx: &mut Checker) -> Result<(), TypeError> {
    cx.check(term, &type_sort())
}
