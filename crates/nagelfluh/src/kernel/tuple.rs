//! Tuples of numbers: the type former `Num`, its introduction the (flattening) tuple and its
//! elimination projection.
//!
//! | rule | |
//! |---|---|
//! | formation | `n : Nat` ⊢ `Num n : Type` |
//! | introduction | `a1 : Num n1 .. ak : Num nk` ⊢ `(a1, .., ak) : Num (n1 + .. + nk)` |
//! | elimination | `v : Num n`, `i` a literal below `n` ⊢ `v.i : Num 1` |
//! | computation | `(a0, .., ak).i ↦ ai`; nested tuples flatten |
//!
//! A float literal is a `Num 1`. A `Nat` element counts as a `Num 1`, so `(1, 2)` is a `Num 2`.
//! Anything else in a tuple (a function, a string) is a type error.

use std::fmt::{self, Formatter};

use super::{
    atom::Int,
    check::{Checker, TypeError},
    elim::{Elim, Intro},
    nat::{NatType, nat_type},
    term::{Symbol, Term},
    universe::type_sort,
};

/// `Num n`: n floats. Child: the width, a `Nat`.
#[derive(PartialEq, Clone, Debug)]
pub struct NumType;

impl Symbol for NumType {
    type Children = [Term; 1];

    fn display(&self, [width]: &[Term; 1], f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "Num {width}")
    }

    fn infer(&self, [width]: &[Term; 1], cx: &mut Checker) -> Result<Term, TypeError> {
        cx.check(width, &nat_type())?;
        Ok(type_sort())
    }
}

pub fn num_type(width: i64) -> Term {
    Term::new(NumType, [Term::new(Int(width), ())])
}

/// The width of a type value that is a `Num`, or 1 for a `Nat`.
pub fn width_of(ty: &Term) -> Option<Term> {
    if ty.get::<NatType>().is_some() {
        return Some(Term::new(Int(1), ()));
    }
    ty.get::<NumType>().map(|(_, [width])| width.clone())
}

/// A width value as a number, when it is a literal.
pub fn literal_width(width: &Term) -> Option<i64> {
    width.get::<Int>().map(|(Int(n), ())| *n)
}

#[derive(PartialEq, Clone, Debug)]
pub struct Tup;

impl Symbol for Tup {
    type Children = Vec<Term>;

    fn rule(&self, children: Self::Children) -> Result<Term, Self::Children> {
        if children.len() == 1 {
            return Ok(children[0].clone());
        }

        let mut new_children = vec![];

        let mut i = 0;
        for c in children.iter().cloned().map(Term::whnf) {
            if let Some((_, t)) = c.get::<Tup>() {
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

    /// The widths of the elements add up; elements of unknown width make an unknown sum.
    fn infer(&self, elements: &Vec<Term>, cx: &mut Checker) -> Result<Term, TypeError> {
        let mut total = 0;
        for element in elements {
            let ty = cx.infer(element)?;
            let width = width_of(&ty).and_then(|w| literal_width(&w));
            let Some(width) = width else {
                return Err(cx.mismatch(&"a number", &cx.show(&ty)));
            };
            total += width;
        }
        Ok(num_type(total))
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

    /// A literal index below a known width.
    fn infer_elim(head: &Term, [index]: &[Term; 1], cx: &mut Checker) -> Result<Term, TypeError> {
        let ty = cx.infer(head)?;
        let width = width_of(&ty).and_then(|w| literal_width(&w));
        let Some(width) = width else {
            return Err(cx.mismatch(&"a number of known width", &cx.show(&ty)));
        };
        cx.check(index, &nat_type())?;
        let at = literal_width(&cx.evaluate(index));
        match at {
            Some(i) if (0..width).contains(&i) => Ok(num_type(1)),
            Some(i) => Err(cx.mismatch(&format!("an index below {width}"), &i)),
            None => Err(cx.mismatch(&"a literal index", &index.to_string())),
        }
    }
}

/// Tuple projection, with children `(tuple, [index])`.
pub type Project = Elim<Tup>;
