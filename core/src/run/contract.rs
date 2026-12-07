//! Whether a value fits a type [23.3], [23.7], [23.8]. Fitting loses something of it, or a
//! function in it does not keep the contract of a function type. That is settled where the
//! function is fitted: given something the type takes, the functions must take it, drop
//! nothing, and give what the type of the result takes. Where the type of the result depends on
//! the argument, the function stays restricted to the type and its result is checked at each
//! call [25.11].

use std::sync::Arc;

use super::{EvalError, Runner};
use crate::{
    deep::deep,
    value::{Value, lost},
};

/// A function fitted at a function type, and whether it did not fit.
pub(super) struct Settled {
    function_type: Value,
    function: Value,
    unfit: bool,
}

impl Runner {
    /// Whether `value` does not fit the type `to`.
    pub(super) fn unfit(&mut self, to: &Value, value: &Value) -> Result<bool, EvalError> {
        if lost(to, value)? {
            return Ok(true);
        }
        deep(|| {
            for record in value.records() {
                if self.record_unfit(to, record)? {
                    return Ok(true);
                }
            }
            if value.functions().is_empty() {
                return Ok(false);
            }
            // The functions fit when they fit one of the function types.
            for function_type in to.functions() {
                if !self.functions_unfit(function_type, value)? {
                    return Ok(false);
                }
            }
            Ok(true)
        })
    }

    /// Whether a pair or a box fits no pair type or box type of `to`: a part of it does not
    /// fit [23.7].
    fn record_unfit(&mut self, to: &Value, record: &Value) -> Result<bool, EvalError> {
        for record_type in to.records() {
            let unfit = match (record_type, record) {
                (Value::Pair(first_type, second_type), Value::Pair(first, second)) => {
                    self.unfit(first_type, first)? || self.unfit(second_type, second)?
                }
                (
                    Value::Box {
                        label: wanted,
                        content: inside,
                    },
                    Value::Box { label, content },
                ) if wanted == label => self.unfit(inside, content)?,
                _ => true,
            };
            if !unfit {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether the functions in `value` do not fit the function type [23.8]. What they drop
    /// while this is asked is not recorded: the fit is.
    fn functions_unfit(&mut self, function_type: &Value, value: &Value) -> Result<bool, EvalError> {
        if let Some(settled) = self.settled.iter().find(|settled| {
            same(&settled.function, value) && same(&settled.function_type, function_type)
        }) {
            return Ok(settled.unfit);
        }
        let before = self.drops;
        self.asking += 1;
        let unfit = self.contract_broken(function_type, value, before);
        self.asking -= 1;
        self.drops = before;
        let unfit = unfit?;
        if matches!(value, Value::Closure(_)) {
            self.settled.push(Settled {
                function_type: function_type.clone(),
                function: value.clone(),
                unfit,
            });
        }
        Ok(unfit)
    }

    fn contract_broken(
        &mut self,
        function_type: &Value,
        value: &Value,
        before: usize,
    ) -> Result<bool, EvalError> {
        let parameter = function_type.domain()?.bounded()?;
        // Together they take all that the type takes.
        let together = value.sure().domain()?;
        if self.unfit(&together, &parameter)? {
            return Ok(true);
        }
        let result_type = self.result_type(function_type, &parameter)?;
        for function in value.functions() {
            let result = self.apply(function, &parameter)?;
            if self.drops > before {
                return Ok(true);
            }
            if result_type.is_known() && self.unfit(&result_type, &result)? {
                return Ok(true);
            }
        }
        Ok(self.drops > before)
    }
}

/// Whether two values are one: the same closure, or types written alike of the same parts.
fn same(first: &Value, second: &Value) -> bool {
    match (first, second) {
        (Value::Closure(first), Value::Closure(second)) => Arc::ptr_eq(first, second),
        (Value::Data { .. }, Value::Data { .. }) => first == second,
        (
            Value::Arrow { from, to },
            Value::Arrow {
                from: other_from,
                to: other_to,
            },
        ) => same(from, other_from) && same(to, other_to),
        _ => false,
    }
}
