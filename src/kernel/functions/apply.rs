//! Application `F X` (SPEC [9.3] to [9.13], `Term.beta` [13.3]) and fit (SPEC section 10).
//! Each alternative of `F` is applied on its own and the results are summed [9.6]. A closure
//! takes the part of `X` that fits its domain (`fitting.rs`), as one whole value; `!` fitting
//! gives `!`.
//! `()` applied to an argument holding `()` is `()` [9.13]; any other single atom gives `!`.
//! A builtin takes its next argument (`builtin.rs`), `within` too (`within.rs`). A tuple of two
//! or more atoms is applied side by side (`side_by_side.rs`). Knows the function atoms (closures,
//! builtins, `fold`, `nat`, `unbox`, `many`, `within`) and the alternatives view; no other kind
//! of atom.

use crate::kernel::{
    alternatives::{AlgebraError, alternatives, within},
    boxed::{Unbox, unbox},
    builtin::{Builtin, apply_builtin},
    closure::Closure,
    evaluation::{EvalError, spend_application, with_budget},
    findings::{Applied, in_body},
    fitting::part,
    fold::{Fold, Nat, apply_fold, apply_nat},
    repeated::{Many, repeated},
    side_by_side::apply_side_by_side,
    sum::nothing,
    term::Term,
    tuple::unit,
    within::{Within, apply_within},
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
pub(in crate::kernel) enum Shape<'a> {
    Unit,
    Function(&'a Closure),
    /// A builtin and the arguments it holds.
    Builtin(&'a Builtin, &'a [Term]),
    /// `fold` and the arguments it holds.
    Fold(&'a [Term]),
    /// `nat`.
    Nat,
    /// `unbox`.
    Unbox,
    /// `many`.
    Many,
    /// `within` and the arguments it holds.
    Within(&'a [Term]),
    /// A single atom that is not a function.
    Other,
    /// Two or more atoms.
    SideBySide(&'a [Term]),
}

pub(in crate::kernel) fn shape(alternative: &[Term]) -> Shape<'_> {
    match alternative {
        [] => Shape::Unit,
        [atom] => {
            if let Some((function, ())) = atom.get::<Closure>() {
                return Shape::Function(function);
            }
            if let Some((Fold, held)) = atom.get::<Fold>() {
                return Shape::Fold(held);
            }
            if atom.get::<Nat>().is_some() {
                return Shape::Nat;
            }
            if atom.get::<Unbox>().is_some() {
                return Shape::Unbox;
            }
            if atom.get::<Many>().is_some() {
                return Shape::Many;
            }
            if let Some((Within, held)) = atom.get::<Within>() {
                return Shape::Within(held);
            }
            match atom.get::<Builtin>() {
                Some((builtin, held)) => Shape::Builtin(builtin, held),
                None => Shape::Other,
            }
        }
        atoms => Shape::SideBySide(atoms),
    }
}

/// `function argument`, both normal forms.
pub fn apply(function: &Term, argument: &Term) -> Result<Term, EvalError> {
    with_budget(|| Ok(apply_detailed(function, argument, false)?.value))
}

/// How much of `argument` fits the domain of `function` (SPEC section 10).
pub fn fits(function: &Closure, argument: &Term) -> Result<Fit, AlgebraError> {
    let fitting = part(argument, &function.domain)?;
    Ok(Applied::taking(nothing(), fitting.term, fitting.exact).fit(argument))
}

/// Application inside a running budget, with what it took of the argument. With `at_least`,
/// a limit of the kernel gives a larger value (`Applied::limited`) instead of an error.
pub(in crate::kernel) fn apply_detailed(
    function: &Term,
    argument: &Term,
    at_least: bool,
) -> Result<Applied, EvalError> {
    let mut merged = Applied::not_a_function();
    for alternative in alternatives(function) {
        let one = match shape(&alternative) {
            Shape::Unit => apply_unit(argument),
            Shape::Other => Applied::not_a_function(),
            Shape::Function(closure) => apply_closure(closure, argument)?,
            Shape::Builtin(builtin, held) => apply_builtin(builtin, held, argument)?,
            Shape::Fold(held) => apply_fold(held, argument)?,
            Shape::Nat => apply_nat(argument)?,
            Shape::Unbox => apply_unbox(argument)?,
            Shape::Many => apply_many(argument)?,
            Shape::Within(held) => apply_within(held, argument)?,
            Shape::SideBySide(atoms) => apply_side_by_side(atoms, argument, at_least)?,
        };
        merged = merged.merge(one)?;
    }
    Ok(merged)
}

/// `() X` is `()` when `X` holds `()` [9.13].
fn apply_unit(argument: &Term) -> Applied {
    let taken = if within(&unit(), argument) {
        unit()
    } else {
        nothing()
    };
    Applied::taking(taken.clone(), taken, true)
}

/// `unbox X`: opens one layer of `{·}`.
fn apply_unbox(argument: &Term) -> Result<Applied, EvalError> {
    spend_application()?;
    Ok(Applied::taking(unbox(argument)?, argument.clone(), true))
}

/// `many T`: `T*`.
fn apply_many(argument: &Term) -> Result<Applied, EvalError> {
    spend_application()?;
    Ok(Applied::taking(repeated(argument), argument.clone(), true))
}

/// The body on the fitting part of `argument`, as one whole value [13.3]. What the body finds
/// is reported at the places inside it, not at the call.
pub(in crate::kernel) fn apply_closure(
    function: &Closure,
    argument: &Term,
) -> Result<Applied, EvalError> {
    spend_application()?;
    let fitting = part(argument, &function.domain)?;
    if fitting.term == nothing() {
        return Ok(Applied::taking(nothing(), nothing(), fitting.exact));
    }
    let value = in_body(|| function.result_on(&fitting.term))?;
    Ok(Applied::taking(value, fitting.term, fitting.exact))
}
