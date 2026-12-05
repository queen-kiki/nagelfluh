//! A function as data: `Opened` holds what a function gives on fresh unknown numbers, and those
//! unknowns. A builtin whose parameter is a function (`Primitive::parameter_function`) cannot
//! compute with a closure, so the kernel applies the argument once to as many fresh numbers as
//! the parameter says and keeps the value; the residual program lowers it as a function of its
//! own. On types (checking) the function is applied to `Num` atoms and must give numbers; no
//! `Opened` is made. Knows closures only through application; no particular primitive.

use std::{
    collections::BTreeSet,
    fmt::{self, Formatter},
};

use crate::kernel::{
    alternatives::alternatives,
    builtin::FunctionShape,
    evaluation::EvalError,
    findings::{FindingKind, record},
    iterate::step,
    looped::{fresh_number, is_number},
    number::num_type,
    sum::nothing,
    term::{Symbol, Term},
    tuple::tuple,
    unknown::Unknown,
};

/// The symbol of an opened function. Children: its value on the fresh numbers (a flat tuple of
/// numbers) and the fresh numbers (a tuple of unknowns).
#[derive(Clone, Debug, PartialEq)]
pub struct Opened;

impl Symbol for Opened {
    type Children = [Term; 2];

    /// `(fresh => value)`.
    fn display(&self, children: &[Term; 2], f: &mut Formatter<'_>) -> fmt::Result {
        let [value, fresh] = children;
        write!(f, "({fresh} => {value})")
    }

    /// A function has no level of its own; what it holds is read by the primitive it is given to.
    fn levels(&self, _: &[Term; 2], _: &mut BTreeSet<u32>) {}
}

impl Opened {
    /// The value and the identities of the fresh numbers it is a function of.
    pub fn parts(children: &[Term; 2]) -> (Term, Vec<u64>) {
        let [value, fresh] = children;
        let identities = alternatives(fresh)
            .into_iter()
            .flatten()
            .filter_map(|atom| atom.get::<Unknown>().map(|(unknown, ())| unknown.identity))
            .collect();
        (value.clone(), identities)
    }
}

/// `function` opened on fresh numbers on `level`, as many as `shape` takes: an `Opened` atom, or
/// `!` with a finding when it does not give as many numbers as `shape` gives.
pub(in crate::kernel) fn open(
    function: &Term,
    shape: FunctionShape,
    level: u32,
) -> Result<Term, EvalError> {
    let fresh: Vec<Term> = (0..shape.takes).map(|_| fresh_number(level)).collect();
    let fresh = tuple(&fresh)?;
    let value = step(function, &fresh)?;
    if value == nothing() {
        return Ok(nothing());
    }
    if !gives_numbers(&value, shape.gives, is_number) {
        record(FindingKind::NotOneNumber);
        return Ok(nothing());
    }
    Ok(Term::new(Opened, [value, fresh]))
}

/// The type of `function` opened on numbers whose type is on `level`: that type, when the
/// function takes as many as `shape` takes and gives as many as it gives, else `!` with a
/// finding.
pub(in crate::kernel) fn open_type(
    function: &Term,
    shape: FunctionShape,
    level: u32,
) -> Result<Term, EvalError> {
    let number = num_type(level);
    let value = step(function, &tuple(&vec![number.clone(); shape.takes])?)?;
    if value == nothing() {
        return Ok(nothing());
    }
    if !gives_numbers(&value, shape.gives, |atom| *atom == number) {
        record(FindingKind::NotOneNumber);
        return Ok(nothing());
    }
    Ok(number)
}

/// Whether `value` is one alternative of `count` atoms, each a number by `is`.
fn gives_numbers(value: &Term, count: usize, is: impl Fn(&Term) -> bool) -> bool {
    match alternatives(value).as_slice() {
        [word] => word.len() == count && word.iter().all(is),
        _ => false,
    }
}
