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
    record::{box_contents, repeated_label},
    term::{Symbol, Term},
    universe::{TypeSort, type_sort},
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
    /// A tuple of types is a type (a record type, say). A tuple of values has the tuple of its
    /// atoms' types, adjacent numbers merged: all numbers make a `Num n`.
    fn infer(&self, elements: &Vec<Term>, cx: &mut Checker) -> Result<Term, TypeError> {
        let types = elements
            .iter()
            .map(|e| cx.infer(e))
            .collect::<Result<Vec<_>, _>>()?;
        if !types.is_empty() && types.iter().all(|t| t.get::<TypeSort>().is_some()) {
            if let Some(label) =
                repeated_label(&elements.iter().map(|e| cx.evaluate(e)).collect::<Vec<_>>())
            {
                return Err(cx.error(format!(
                    "label {label} twice makes a sum; sums are not built"
                )));
            }
            return Ok(type_sort());
        }
        let mut atoms: Vec<Term> = Vec::new();
        for ty in &types {
            row_atoms(ty, &mut atoms)
                .map_err(|()| cx.mismatch(&"a number or a box", &cx.show(ty)))?;
        }
        if let Some(label) = repeated_label(&atoms) {
            return Err(cx.error(format!(
                "label {label} twice makes a sum; sums are not built"
            )));
        }
        if let Some(width) = variable_width(&atoms, cx) {
            return Ok(Term::new(NumType, [width]));
        }
        Ok(row_type(atoms))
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

    /// A literal index below the number of positions; a number is one position per component,
    /// a box one position, and the result is the type of the atom there.
    fn infer_elim(head: &Term, [index]: &[Term; 1], cx: &mut Checker) -> Result<Term, TypeError> {
        let ty = cx.infer(head)?;
        let mut atoms = Vec::new();
        row_atoms(&ty, &mut atoms).map_err(|()| cx.mismatch(&"a tuple", &cx.show(&ty)))?;
        let mut positions = Vec::new();
        for atom in atoms {
            match width_of(&atom).map(|w| literal_width(&w)) {
                Some(Some(width)) => positions.extend((0..width).map(|_| num_type(1))),
                Some(None) => return Err(cx.mismatch(&"a number of known width", &cx.show(&ty))),
                None => positions.push(atom),
            }
        }
        cx.check(index, &nat_type())?;
        let count = positions.len();
        match literal_width(&cx.evaluate(index)) {
            Some(i) if (0..count as i64).contains(&i) => Ok(positions[i as usize].clone()),
            Some(i) => Err(cx.mismatch(&format!("an index below {count}"), &i)),
            None => Err(cx.mismatch(&"a literal index", &index.to_string())),
        }
    }
}

/// Tuple projection, with children `(tuple, [index])`.
pub type Project = Elim<Tup>;

/// Appends the atoms of a value type: a number type, a box type, or a tuple of them. `Err` for
/// anything else.
fn row_atoms(ty: &Term, atoms: &mut Vec<Term>) -> Result<(), ()> {
    if let Some((_, elements)) = ty.get::<Tup>() {
        for element in elements {
            row_atoms(element, atoms)?;
        }
        return Ok(());
    }
    if let Some(width) = width_of(ty) {
        atoms.push(Term::new(NumType, [width]));
        return Ok(());
    }
    if box_contents(ty).is_some() {
        atoms.push(ty.clone());
        return Ok(());
    }
    Err(())
}

/// The type of a tuple of atoms of these types: adjacent numbers of literal width merged, one atom
/// alone is itself, none is `Num 0`.
fn row_type(atoms: Vec<Term>) -> Term {
    let mut merged: Vec<Term> = Vec::new();
    for atom in atoms {
        let width = width_of(&atom).and_then(|w| literal_width(&w));
        let last = merged
            .last()
            .and_then(width_of)
            .and_then(|w| literal_width(&w));
        match (last, width) {
            (Some(a), Some(b)) => *merged.last_mut().expect("a last atom") = num_type(a + b),
            _ => merged.push(atom),
        }
    }
    match merged.len() {
        0 => num_type(0),
        1 => merged.remove(0),
        _ => Term::new(Tup, merged),
    }
}

/// The width of a tuple of numbers some of whose widths are variables: their sum through the
/// checker's `+`. `None` when an atom is not a number, all widths are literals, or the checker
/// cannot add.
fn variable_width(atoms: &[Term], cx: &Checker) -> Option<Term> {
    let widths: Vec<Term> = atoms
        .iter()
        .map(|a| a.get::<NumType>().map(|(_, [w])| w.clone()))
        .collect::<Option<_>>()?;
    if widths.iter().all(|w| literal_width(w).is_some()) {
        return None;
    }
    let mut widths = widths.into_iter();
    let first = widths.next()?;
    widths.try_fold(first, |sum, w| cx.nat_add(&sum, &w))
}
