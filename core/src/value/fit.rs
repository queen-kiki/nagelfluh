//! Fitting [23.1] to [23.4]: the part of a value that fits a type, and whether fitting loses
//! something. Data meets the data in the type; a pair meets a pair type side by side, a box a
//! box type; a function fitted at `A -> B` is itself, tested where it is fitted, and at a
//! function type whose result depends on the argument it is restricted to it, which takes what
//! both take; alternatives and "or nothing" are fitted part by part; anything else gives
//! nothing. Meeting a type is fitting, except that a function met with any function type is
//! restricted to it [14.12]. Whether a function keeps the contract of a function type needs a
//! run, and is `run/contract.rs`.

use std::sync::Arc;

use super::Value;
use crate::{
    data::{Data, DataError},
    deep::deep,
};

/// The part of `value` that fits the type `to`.
pub fn fit(to: &Value, value: &Value) -> Result<Value, DataError> {
    fitted(to, value, Restrict::Dependent)
}

/// `value` met with the type `to`: what fits it, a function restricted to the function type.
pub fn met(to: &Value, value: &Value) -> Result<Value, DataError> {
    fitted(to, value, Restrict::Always)
}

/// At which function types a function is restricted. Closed: fitting and meeting.
#[derive(Clone, Copy)]
enum Restrict {
    /// Only at one whose result depends on the argument; at `A -> B` it is tested.
    Dependent,
    /// At every one.
    Always,
}

fn fitted(to: &Value, value: &Value, restrict: Restrict) -> Result<Value, DataError> {
    deep(|| match value {
        Value::Data { data, known } => fit_data(to, data, *known),
        Value::Alternatives(first, second) => Ok(Value::Alternatives(
            Arc::new(fitted(to, first, restrict)?),
            Arc::new(fitted(to, second, restrict)?),
        )),
        Value::Maybe(inside) => Ok(fitted(to, inside, restrict)?.or_nothing()),
        Value::Pair(..)
        | Value::Box { .. }
        | Value::Closure(_)
        | Value::Cast { .. }
        | Value::Arrow { .. }
        | Value::Some(_) => fit_whole(to, value, restrict),
    })
}

/// Data fitted at the type `to`: what it shares with the data in `to`. Known when both are;
/// something, when all of it is within data that is known; else it may be nothing [23.1].
fn fit_data(to: &Value, data: &Data, known: bool) -> Result<Value, DataError> {
    let takes = to.data_part();
    let all_taken = data.within(&takes)?;
    // What is within the type meets it as itself.
    let kept = if all_taken {
        data.clone()
    } else {
        data.meet(&takes)?
    };
    if known && to.data_known() {
        return Ok(Value::known(kept));
    }
    let something = Value::within(kept);
    Ok(if to.data_known() && all_taken {
        something
    } else {
        something.or_nothing()
    })
}

/// The type `of` narrowed to the data that `takes` takes [22.3].
pub(super) fn narrowed(takes: &Value, of: &Value) -> Result<Value, DataError> {
    Ok(match of {
        Value::Data { data, known } => fit_data(takes, data, *known)?,
        Value::Alternatives(first, second) => Value::Alternatives(
            Arc::new(narrowed(takes, first)?),
            Arc::new(narrowed(takes, second)?),
        ),
        Value::Maybe(inside) => narrowed(takes, inside)?.or_nothing(),
        other => other.clone(),
    })
}

/// A pair, a box or a function fitted at each part of the type that is of its kind.
fn fit_whole(to: &Value, value: &Value, restrict: Restrict) -> Result<Value, DataError> {
    match (to, value) {
        (Value::Alternatives(first, second), _) => Ok(Value::Alternatives(
            Arc::new(fit_whole(first, value, restrict)?),
            Arc::new(fit_whole(second, value, restrict)?),
        )),
        (Value::Maybe(inside), _) => Ok(fit_whole(inside, value, restrict)?.or_nothing()),
        // A record whose part does not fit does not fit: the pair and the box are strict.
        (Value::Pair(first_type, second_type), Value::Pair(first, second)) => {
            let first = fitted(first_type, first, restrict)?;
            Ok(first.tuple(fitted(second_type, second, restrict)?)?)
        }
        (
            Value::Box {
                label: wanted,
                content: inside,
            },
            Value::Box { label, content },
        ) if wanted == label => Ok(fitted(inside, content, restrict)?.boxed(label.clone())),
        (function_type, function) if function_type.is_function() && function.is_function() => {
            restricted(function, function_type, restrict)
        }
        _ => Ok(Value::nothing()),
    }
}

/// A function fitted at a function type: at `A -> B` the function as it is unless `restrict`
/// says always, at any other function type the function restricted to it. Nothing when they
/// take nothing in common; that when they certainly take something; else that, or nothing.
fn restricted(function: &Value, to: &Value, restrict: Restrict) -> Result<Value, DataError> {
    let restricted = Value::Cast {
        function: Arc::new(function.clone()),
        to: Arc::new(to.clone()),
    };
    let takes = restricted.domain()?;
    // At `A -> B` the function is tested and stays as it is. A type whose result depends on
    // the argument stays with it: that can only be settled at each call.
    let kept = match (to, restrict) {
        (Value::Arrow { .. }, Restrict::Dependent) => function.clone(),
        _ => restricted,
    };
    Ok(if takes.is_absent()? {
        Value::nothing()
    } else if takes.is_present()? {
        kept
    } else {
        kept.or_nothing()
    })
}

/// Whether fitting `value` at `to` loses something: a part of the value is not taken, or the
/// type is not known exactly and the value is something. A fit against a type that is only
/// bounded proves nothing [23.3].
pub fn lost(to: &Value, value: &Value) -> Result<bool, DataError> {
    Ok(misses(to, value)? || (!to.is_known() && !value.is_absent()?))
}

/// Whether some part of `value` is not taken by the type `to` [23.2].
fn misses(to: &Value, value: &Value) -> Result<bool, DataError> {
    deep(|| match value {
        Value::Data { data, .. } => Ok(!data.within(&to.data_part())?),
        Value::Alternatives(first, second) => Ok(misses(to, first)? || misses(to, second)?),
        Value::Maybe(inside) => misses(to, inside),
        Value::Pair(..)
        | Value::Box { .. }
        | Value::Closure(_)
        | Value::Cast { .. }
        | Value::Arrow { .. }
        | Value::Some(_) => misses_whole(to, value),
    })
}

/// Whether no part of the type takes all of a pair, a box or a function.
fn misses_whole(to: &Value, value: &Value) -> Result<bool, DataError> {
    match (to, value) {
        (Value::Alternatives(first, second), _) => {
            Ok(misses_whole(first, value)? && misses_whole(second, value)?)
        }
        (Value::Pair(first_type, second_type), Value::Pair(first, second)) => {
            Ok(misses(first_type, first)? || misses(second_type, second)?)
        }
        (
            Value::Box {
                label: wanted,
                content: inside,
            },
            Value::Box { label, content },
        ) if wanted == label => misses(inside, content),
        (function_type, function) => Ok(!(function_type.is_function() && function.is_function())),
    }
}
