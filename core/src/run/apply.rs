//! Application [24.14] to [24.23]. A function runs on the part of the argument that
//! fits its domain; alternatives each apply; nothing applied is nothing; a pair of functions
//! is not a function. A function given nothing gives nothing, and given what may be nothing,
//! what may be nothing.

use super::{EvalError, Runner};
use crate::{
    findings::{FindingKind, Misfit},
    value::{Value, fit, lost},
};

impl Runner {
    /// `function argument`, with what the application drops recorded.
    pub(super) fn applied(
        &mut self,
        function: &Value,
        argument: &Value,
    ) -> Result<Value, EvalError> {
        if function.has_more_than_functions()? && !argument.is_absent()? {
            self.found(FindingKind::NotAFunction, None);
        }
        // What holds no function takes no argument: that is said once, above.
        if function.has_function() {
            self.argument_met(function, argument)?;
        }
        self.apply(function, argument)
    }

    /// Records the argument that does not fit what `function` takes. Alternatives of functions
    /// take what any of them takes; nothing applied drops nothing, so a function that may be
    /// nothing is asked as the function it may be [25.7].
    fn argument_met(&mut self, function: &Value, argument: &Value) -> Result<(), EvalError> {
        let domain = function.sure().domain();
        if !function.is_absent()? && lost(&domain, argument)? {
            let misfit = Misfit {
                value: argument.clone(),
                to: domain,
            };
            self.found(FindingKind::ArgumentDropped, Some(misfit));
        }
        Ok(())
    }

    fn apply(&mut self, function: &Value, argument: &Value) -> Result<Value, EvalError> {
        match function {
            Value::Closure(_) | Value::Cast { .. } | Value::Arrow { .. } => {
                let parameter = fit(&function.domain(), argument)?;
                self.run_function(function, &parameter)
            }
            Value::Alternatives(first, second) => {
                let first = self.apply(first, argument)?;
                Ok(first.sum(self.apply(second, argument)?))
            }
            Value::Maybe(inside) => Ok(self.apply(inside, argument)?.or_nothing()),
            Value::Data { known, .. } => Ok(Value::Data {
                data: crate::data::Data::nothing(),
                known: *known,
            }),
            Value::Pair(..) | Value::Box { .. } => Ok(Value::nothing()),
        }
    }

    /// The function on a parameter that fits its domain.
    fn run_function(&mut self, function: &Value, parameter: &Value) -> Result<Value, EvalError> {
        match function {
            Value::Closure(closure) => {
                if parameter.is_absent()? {
                    return Ok(Value::nothing());
                }
                let result = self.eval(
                    &closure.body,
                    &closure
                        .environment
                        .with_named(&closure.parameter, parameter.clone()),
                )?;
                Ok(if parameter.is_present()? {
                    result
                } else {
                    result.or_nothing()
                })
            }
            Value::Arrow { to, .. } => {
                if parameter.is_absent()? {
                    return Ok(Value::nothing());
                }
                let result = to.as_ref().clone();
                Ok(if parameter.is_present()? {
                    result
                } else {
                    result.or_nothing()
                })
            }
            Value::Cast {
                function: restricted,
                to,
            } => {
                self.argument_met(restricted, parameter)?;
                let result = self.apply(restricted, parameter)?;
                let result_type = self.result_type(to, parameter)?;
                if lost(&result_type, &result)? {
                    let misfit = Misfit {
                        value: result.clone(),
                        to: result_type.clone(),
                    };
                    self.found(FindingKind::ResultDropped, Some(misfit));
                }
                Ok(fit(&result_type, &result)?)
            }
            _ => Ok(Value::nothing()),
        }
    }

    /// The type a function type gives for the results on `parameter`. `A -> B` gives `B`, also
    /// for a parameter that may be nothing.
    fn result_type(
        &mut self,
        function_type: &Value,
        parameter: &Value,
    ) -> Result<Value, EvalError> {
        match function_type {
            Value::Arrow { to, .. } => Ok(to.as_ref().clone()),
            other => self.run_function(other, parameter),
        }
    }
}
