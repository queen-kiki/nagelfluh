//! Running a parsed program with its givens supplied as values (a run) or as their types (a
//! check, one level up [28.6]). The values a program reads from around it, modules and the
//! names of its environment, are known in both.

use nagelfluh_core::{
    run::{EvalError, Given as CheckGiven, Outcome, Seen, check, check_seen, run, run_seen},
    value::Value,
};

use super::Parsed;

/// How the givens of a program are supplied.
pub enum Supply<'a> {
    /// One value per given, in order.
    Values(&'a [Value]),
    /// The types of the givens: the run is a check, its value a type of the program's.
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
        Supply::Values(values) => Ok(run(&parsed.program, &values_of(parsed, values)?)?),
        Supply::Types => Ok(check(&parsed.program, &types_of(parsed))?),
    }
}

/// `evaluate_parsed`, and the value at each place, or for `Types` the type.
pub fn evaluate_seen(parsed: &Parsed, supply: Supply) -> Result<(Outcome, Seen), SupplyError> {
    match supply {
        Supply::Values(values) => Ok(run_seen(&parsed.program, &values_of(parsed, values)?)?),
        Supply::Types => Ok(check_seen(&parsed.program, &types_of(parsed))?),
    }
}

/// What a run is given, outermost first: what the program reads from around it, then the
/// values of its givens.
fn values_of(parsed: &Parsed, values: &[Value]) -> Result<Vec<Value>, SupplyError> {
    if values.len() != parsed.givens.len() {
        return Err(SupplyError::Count {
            expected: parsed.givens.len(),
            supplied: values.len(),
        });
    }
    Ok(parsed.around().chain(values.iter().cloned()).collect())
}

/// What a check is given: what the program reads from around it as it is, each given as its
/// type.
fn types_of(parsed: &Parsed) -> Vec<CheckGiven> {
    let around = parsed.around().map(CheckGiven::Value);
    let givens = parsed.givens.iter();
    around
        .chain(givens.map(|given| CheckGiven::Type(given.type_of.clone())))
        .collect()
}
