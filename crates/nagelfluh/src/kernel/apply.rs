//! Application `F X` (SPEC [9.3] to [9.13], `Term.beta` [13.3]) and fit (SPEC section 10).
//! Each alternative of `F` is applied on its own and the results are summed [9.6]. A closure
//! takes the part of `X` that fits its domain (`fitting.rs`), as one whole value; `!` fitting
//! gives `!`.
//! `()` applied to an argument holding `()` is `()` [9.13]; any other single atom gives `!`.
//! A tuple of two or more atoms is applied side by side, which is not built yet
//! (`apply_side_by_side`). Knows closures and the alternatives view; no other kind of atom.

use super::{
    alternatives::{AlgebraError, alternatives, within},
    closure::Closure,
    evaluation::{EvalError, spend_application, with_budget},
    fitting::part,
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
    /// Some of the argument fits and some does not; what does not is dropped.
    Part,
    /// The kernel could not compute the part for some alternative and kept it whole.
    Unknown,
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
pub fn fits(function: &Closure, argument: &Term) -> Result<Fit, AlgebraError> {
    let fitting = part(argument, &function.domain)?;
    Ok(if !fitting.exact {
        Fit::Unknown
    } else if fitting.term == nothing() && *argument != nothing() {
        Fit::Nothing
    } else if within(argument, &fitting.term) {
        Fit::All
    } else {
        Fit::Part
    })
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
    let fitting = part(argument, &function.domain)?.term;
    if fitting == nothing() {
        return Ok(nothing());
    }
    function.result_on(&fitting)
}

/// A tuple of `atoms` functions applied side by side [9.17]: where tuples of functions plug in.
fn apply_side_by_side(atoms: usize, _argument: &Term) -> Result<Term, EvalError> {
    Err(EvalError::SideBySide { atoms })
}
