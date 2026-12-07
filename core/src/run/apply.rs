//! Application [24.14] to [24.24]. A function runs on the part of the argument that
//! fits its domain; alternatives each apply; nothing applied is nothing. Each part of a pair is
//! given the whole argument, `(f, g) z = (f z, g z)`: the argument is not cut. Data and a box,
//! labelled or not, are constants: applied, each gives itself, or nothing when the argument is
//! nothing, so that what fails stays failed. A function given nothing gives nothing, and given
//! what may be nothing, what may be nothing. Some function of a type gives something of the type
//! its type gives.

use super::{EvalError, Runner};
use crate::{
    findings::{FindingKind, Misfit},
    value::{Value, fit},
};

impl Runner {
    /// `function argument`, with what the application drops recorded.
    pub(super) fn applied(
        &mut self,
        function: &Value,
        argument: &Value,
    ) -> Result<Value, EvalError> {
        if !function.takes_arguments() && !function.is_absent()? && !argument.is_absent()? {
            self.found(FindingKind::AppliesConstant, None);
        }
        self.applied_parts(function, argument)
    }

    /// `function argument`, each part of a pair given the whole argument, with what each part
    /// drops recorded.
    fn applied_parts(&mut self, function: &Value, argument: &Value) -> Result<Value, EvalError> {
        if let Value::Pair(first, second) = function {
            let first = self.applied_parts(first, argument)?;
            let second = self.applied_parts(second, argument)?;
            return Ok(first.tuple(second)?);
        }
        if function.has_function() {
            self.argument_met(function, argument)?;
        }
        self.apply(function, argument)
    }

    /// Records the argument that does not fit what `function` takes. Alternatives of functions
    /// take what any of them takes; nothing applied drops nothing, so a function that may be
    /// nothing is asked as the function it may be [25.7].
    fn argument_met(&mut self, function: &Value, argument: &Value) -> Result<(), EvalError> {
        let domain = function.sure().domain()?;
        if !function.is_absent()? && self.unfit(&domain, argument)? {
            let misfit = Misfit {
                value: argument.clone(),
                to: domain,
            };
            self.found(FindingKind::ArgumentDropped, Some(misfit));
        }
        Ok(())
    }

    /// `function argument`, without asking whether the argument fits.
    pub(super) fn apply(&mut self, function: &Value, argument: &Value) -> Result<Value, EvalError> {
        match function {
            Value::Closure(_) | Value::Cast { .. } | Value::Arrow { .. } | Value::Some(_) => {
                let parameter = fit(&function.domain()?, argument)?;
                self.run_function(function, &parameter)
            }
            Value::Alternatives(first, second) => {
                if let Some(joined) = self.joined(function, argument)? {
                    return Ok(joined);
                }
                let first = self.apply(first, argument)?;
                Ok(first.sum(self.apply(second, argument)?))
            }
            Value::Maybe(inside) => Ok(self.apply(inside, argument)?.or_nothing()),
            Value::Pair(first, second) => {
                let first = self.apply(first, argument)?;
                Ok(first.tuple(self.apply(second, argument)?)?)
            }
            Value::Data { .. } | Value::Box { .. } => constant(function, argument),
        }
    }

    /// What alternatives of functions give for an argument that is not known, when it cannot
    /// be told which of them it reaches and each gives data: the join of what each gives for
    /// its part. It is something when the argument is and each gives something. `None` where
    /// each alternative is reached for certain or not at all, and where one gives what is
    /// not data: then each answers for itself.
    fn joined(&mut self, function: &Value, argument: &Value) -> Result<Option<Value>, EvalError> {
        let functions = function.functions();
        if argument.is_known() || functions.len() < 2 || function.has_more_than_functions()? {
            return Ok(None);
        }
        let mut data = crate::data::Data::nothing();
        let (mut certain, mut something) = (true, argument.is_present()?);
        for alternative in functions {
            let parameter = fit(&alternative.domain()?, argument)?;
            if parameter.is_absent()? {
                continue;
            }
            certain &= parameter.is_present()?;
            let result = self.run_function(alternative, parameter.sure())?;
            if result.has_more_than_data() {
                return Ok(None);
            }
            something &= result.is_present()?;
            data = data.sum(&result.data_part());
        }
        if certain {
            return Ok(None);
        }
        let joined = Value::within(data);
        Ok(Some(if something {
            joined
        } else {
            joined.or_nothing()
        }))
    }

    /// The function on a parameter that fits its domain. Over 60 lines: one arm per kind of
    /// function.
    pub(super) fn run_function(
        &mut self,
        function: &Value,
        parameter: &Value,
    ) -> Result<Value, EvalError> {
        match function {
            Value::Closure(closure) => {
                if parameter.is_absent()? {
                    return Ok(Value::nothing());
                }
                // The body runs only when the parameter is something, so it runs on the
                // parameter as something [24.20].
                let result = self.eval(
                    &closure.body,
                    &closure
                        .environment
                        .with_named(&closure.parameter, parameter.sure().clone()),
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
                // What the restricted function does not take of what its type lets through
                // [25.10].
                self.argument_met(restricted, parameter)?;
                let result = self.apply(restricted, parameter)?;
                let result_type = self.result_type(to, parameter)?;
                if self.unfit(&result_type, &result)? {
                    let misfit = Misfit {
                        value: result.clone(),
                        to: result_type.clone(),
                    };
                    self.found(FindingKind::ResultDropped, Some(misfit));
                }
                Ok(fit(&result_type, &result)?)
            }
            // Some function of a type gives something of the type its type gives: a function
            // gives something for all it takes.
            Value::Some(of) => {
                if parameter.is_absent()? {
                    return Ok(Value::nothing());
                }
                let result = self.result_type(of, parameter)?.bounded()?;
                Ok(if parameter.is_present()? {
                    result
                } else {
                    result.or_nothing()
                })
            }
            _ => Ok(Value::nothing()),
        }
    }

    /// The type a function type gives for the results on `parameter`. `A -> B` gives `B`, also
    /// for a parameter that may be nothing.
    pub(super) fn result_type(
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

/// A constant applied to `argument`: itself, nothing when the argument is nothing, and what may
/// be nothing when it may be.
fn constant(constant: &Value, argument: &Value) -> Result<Value, EvalError> {
    if argument.is_absent()? {
        return Ok(Value::nothing());
    }
    Ok(match argument.is_present()? {
        true => constant.clone(),
        false => constant.clone().or_nothing(),
    })
}
