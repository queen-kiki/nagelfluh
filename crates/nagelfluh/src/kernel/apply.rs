//! Application `F X` (SPEC [9.3] to [9.13], `Term.beta` [13.3]) and fit (SPEC section 10).
//! Each alternative of `F` is applied on its own and the results are summed [9.6]. A closure
//! takes the alternatives of `X` that fit its domain, as one whole value; none fitting is `!`.
//! `()` applied to an argument holding `()` is `()` [9.13]; any other single atom gives `!`.
//! A tuple of two or more atoms is applied side by side, which is not built yet
//! (`apply_side_by_side`). Knows closures and the alternatives view; no other kind of atom.

use super::{
    alternatives::{Alternative, alternatives, covers, from_alternatives, within},
    closure::Closure,
    evaluation::{EvalError, spend_application, with_budget},
    sum::{nothing, sum},
    term::Term,
    tuple::unit,
};

/// How much of an argument fits a domain: what a checker turns into fine, error or warning.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fit {
    /// Every alternative fits; also `!`, which has none.
    All,
    /// No alternative fits, and there is at least one.
    Nothing,
    /// Some alternatives fit and some do not; those that do not are dropped.
    Part,
}

/// What one alternative of a function position is, for application, `dom` and `cod`.
pub(super) enum Shape<'a> {
    Unit,
    Function(&'a Closure),
    /// A single atom that is not a function.
    Other,
    /// Two or more atoms.
    SideBySide(usize),
}

pub(super) fn shape(alternative: &[Term]) -> Shape<'_> {
    match alternative {
        [] => Shape::Unit,
        [atom] => match atom.get::<Closure>() {
            Some((function, ())) => Shape::Function(function),
            None => Shape::Other,
        },
        atoms => Shape::SideBySide(atoms.len()),
    }
}

/// `function argument`, both normal forms.
pub fn apply(function: &Term, argument: &Term) -> Result<Term, EvalError> {
    with_budget(|| apply_values(function, argument))
}

/// How much of `argument` fits the domain of `function` (SPEC section 10).
pub fn fits(function: &Closure, argument: &Term) -> Fit {
    let all = alternatives(argument).len();
    match fitting(&function.domain, argument).len() {
        n if n == all => Fit::All,
        0 => Fit::Nothing,
        _ => Fit::Part,
    }
}

/// The alternatives `u` of `argument` that fit `domain`: `lift u` within it, as the kernel can
/// show it.
fn fitting(domain: &Term, argument: &Term) -> Vec<Alternative> {
    let domain = alternatives(domain);
    alternatives(argument)
        .into_iter()
        .filter(|word| {
            let lifted: Alternative = word.iter().map(Term::lift_atom).collect();
            domain.iter().any(|wider| covers(wider, &lifted))
        })
        .collect()
}

/// Application inside a running budget.
pub(super) fn apply_values(function: &Term, argument: &Term) -> Result<Term, EvalError> {
    let results = alternatives(function)
        .iter()
        .map(|alternative| match shape(alternative) {
            Shape::Unit if within(&unit(), argument) => Ok(unit()),
            Shape::Unit | Shape::Other => Ok(nothing()),
            Shape::Function(closure) => apply_closure(closure, argument),
            Shape::SideBySide(atoms) => apply_side_by_side(atoms, argument),
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(sum(&results)?)
}

/// The body on the fitting part of `argument`, as one whole value [13.3].
fn apply_closure(function: &Closure, argument: &Term) -> Result<Term, EvalError> {
    spend_application()?;
    let part = fitting(&function.domain, argument);
    if part.is_empty() {
        return Ok(nothing());
    }
    function.result_on(&from_alternatives(part))
}

/// A tuple of `atoms` functions applied side by side [9.17]: where tuples of functions plug in.
fn apply_side_by_side(atoms: usize, _argument: &Term) -> Result<Term, EvalError> {
    Err(EvalError::SideBySide { atoms })
}
