//! Running a parsed program with its givens supplied as values (a run) or checking it (a
//! check, one level up [28.6]). A file with givens is a record that ends in a function of the
//! first (`root.rs`): a run applies it to each value in turn, and a check checks it as it is,
//! each function where it is written, on its domain. The values a program reads from around it,
//! modules and the names of its environment, are known in both.

use nagelfluh_core::{
    run::{
        EvalError, Given as CheckGiven, Outcome, Seen, Stop, check, check_seen, check_seen_until,
        check_until, run, run_seen, run_until,
    },
    value::Value,
};

use nagelfluh_core::program::Program;

use super::Parsed;

/// How the givens of a program are supplied.
pub enum Supply<'a> {
    /// One value per given, in order.
    Values(&'a [Value]),
    /// No values: the run is a check, its value a type of the program's.
    Types,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum SupplyError {
    #[error("{supplied} values for {expected} givens")]
    Count { expected: usize, supplied: usize },
    #[error(transparent)]
    Stopped(#[from] EvalError),
}

/// `parsed` run with its givens supplied by `supply`. For `Types` the value is the checked type.
pub fn evaluate_parsed(parsed: &Parsed, supply: Supply) -> Result<Outcome, SupplyError> {
    match supply {
        Supply::Values(values) => Ok(run(&applied(parsed, values)?, &values_of(parsed, values))?),
        Supply::Types => Ok(check(&parsed.program, &types_of(parsed))?),
    }
}

/// `evaluate_parsed`, ended by `stop`.
pub fn evaluate_until(
    parsed: &Parsed,
    supply: Supply,
    stop: &Stop,
) -> Result<Outcome, SupplyError> {
    match supply {
        Supply::Values(values) => {
            let program = applied(parsed, values)?;
            Ok(run_until(&program, &values_of(parsed, values), stop)?)
        }
        Supply::Types => Ok(check_until(&parsed.program, &types_of(parsed), stop)?),
    }
}

/// The check of `parsed`, and the type at each place, ended by `stop`.
pub fn check_seen_parsed_until(
    parsed: &Parsed,
    stop: &Stop,
) -> Result<(Outcome, Seen), SupplyError> {
    Ok(check_seen_until(&parsed.program, &types_of(parsed), stop)?)
}

/// `evaluate_parsed`, and the value at each place, or for `Types` the type.
pub fn evaluate_seen(parsed: &Parsed, supply: Supply) -> Result<(Outcome, Seen), SupplyError> {
    match supply {
        Supply::Values(values) => {
            let program = applied(parsed, values)?;
            Ok(run_seen(&program, &values_of(parsed, values))?)
        }
        Supply::Types => Ok(check_seen(&parsed.program, &types_of(parsed))?),
    }
}

/// The program applied to its givens in order, each an input: the last given is the innermost.
fn applied(parsed: &Parsed, values: &[Value]) -> Result<Program, SupplyError> {
    let count = parsed.givens.len();
    if values.len() != count {
        return Err(SupplyError::Count {
            expected: count,
            supplied: values.len(),
        });
    }
    let raised = parsed.program.raised(0, count);
    Ok((0..count)
        .rev()
        .fold(raised, |function, given| Program::Apply {
            function: std::sync::Arc::new(function),
            argument: std::sync::Arc::new(Program::Variable(given)),
        }))
}

/// What a run is given, outermost first: what the program reads from around it, then the
/// values of its givens in order.
fn values_of(parsed: &Parsed, values: &[Value]) -> Vec<Value> {
    parsed.around().chain(values.iter().cloned()).collect()
}

/// What a check is given: what the program reads from around it, as it is.
fn types_of(parsed: &Parsed) -> Vec<CheckGiven> {
    parsed.around().map(CheckGiven::Value).collect()
}
