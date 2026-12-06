//! Fitting (Lean: `fit`, `Lost`): the part of a value that fits a type, and whether fitting
//! loses something. Data meets the data in the type; a pair meets a pair type side by side, a
//! box a box type; a function meets a function type as the function restricted to it;
//! alternatives and "or nothing" are fitted part by part; anything else gives nothing.

use std::sync::Arc;

use super::Value;
use crate::{data::DataError, deep::deep};

/// The part of `value` that fits the type `to`.
pub fn fit(to: &Value, value: &Value) -> Result<Value, DataError> {
    deep(|| match value {
        Value::Data { data, known } => {
            let takes = to.data_part();
            // What is within the type meets it as itself.
            let kept = if data.within(&takes)? {
                data.clone()
            } else {
                data.meet(&takes)?
            };
            Ok(Value::Data {
                data: kept,
                known: *known && to.data_known(),
            })
        }
        Value::Alternatives(first, second) => Ok(Value::Alternatives(
            Arc::new(fit(to, first)?),
            Arc::new(fit(to, second)?),
        )),
        Value::Maybe(inside) => Ok(fit(to, inside)?.or_nothing()),
        Value::Pair(..)
        | Value::Box { .. }
        | Value::Closure(_)
        | Value::Cast { .. }
        | Value::Arrow { .. } => fit_whole(to, value),
    })
}

/// A pair, a box or a function fitted at each part of the type that is of its kind.
fn fit_whole(to: &Value, value: &Value) -> Result<Value, DataError> {
    match (to, value) {
        (Value::Alternatives(first, second), _) => Ok(Value::Alternatives(
            Arc::new(fit_whole(first, value)?),
            Arc::new(fit_whole(second, value)?),
        )),
        (Value::Maybe(inside), _) => Ok(fit_whole(inside, value)?.or_nothing()),
        (Value::Pair(first_type, second_type), Value::Pair(first, second)) => Ok(Value::Pair(
            Arc::new(fit(first_type, first)?),
            Arc::new(fit(second_type, second)?),
        )),
        (
            Value::Box {
                label: wanted,
                content: inside,
            },
            Value::Box { label, content },
        ) if wanted == label => Ok(Value::Box {
            label: label.clone(),
            content: Arc::new(fit(inside, content)?),
        }),
        (function_type, function) if function_type.is_function() && function.is_function() => {
            Ok(Value::Cast {
                function: Arc::new(function.clone()),
                to: Arc::new(function_type.clone()),
            })
        }
        _ => Ok(Value::nothing()),
    }
}

/// Whether fitting `value` at `to` loses something: a part of the value is not taken, or the
/// type is not known exactly and the value is something. A fit against a type that is only
/// bounded proves nothing.
pub fn lost(to: &Value, value: &Value) -> Result<bool, DataError> {
    Ok(misses(to, value)? || (!to.is_known() && !value.is_absent()?))
}

/// Whether some part of `value` is not taken by the type `to`.
fn misses(to: &Value, value: &Value) -> Result<bool, DataError> {
    deep(|| match value {
        Value::Data { data, .. } => Ok(!data.within(&to.data_part())?),
        Value::Alternatives(first, second) => Ok(misses(to, first)? || misses(to, second)?),
        Value::Maybe(inside) => misses(to, inside),
        Value::Pair(..)
        | Value::Box { .. }
        | Value::Closure(_)
        | Value::Cast { .. }
        | Value::Arrow { .. } => misses_whole(to, value),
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
