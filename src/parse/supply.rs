//! Running a parsed program with its givens supplied as values (a run) or as their types (a
//! check, one level up [28.6]). A program with givens is a function: its body is run on the
//! record of their values, or checked on the type of that record, as the core runs and checks
//! the body of any function. The values a program reads from around it, modules and the names
//! of its environment, are known in both.

use nagelfluh_core::{
    run::{
        EvalError, Given as CheckGiven, Outcome, Seen, Stop, check, check_seen, check_seen_until,
        check_until, run, run_seen, run_until,
    },
    value::Value,
};

use super::{Parsed, record::record};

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
    #[error(transparent)]
    Record(nagelfluh_core::data::DataError),
}

/// `parsed` run with its givens supplied by `supply`. For `Types` the value is the checked type.
pub fn evaluate_parsed(parsed: &Parsed, supply: Supply) -> Result<Outcome, SupplyError> {
    match supply {
        Supply::Values(values) => Ok(run(parsed.body(), &values_of(parsed, values)?)?),
        Supply::Types => Ok(check(parsed.body(), &types_of(parsed)?)?),
    }
}

/// `evaluate_parsed`, ended by `stop`.
pub fn evaluate_until(
    parsed: &Parsed,
    supply: Supply,
    stop: &Stop,
) -> Result<Outcome, SupplyError> {
    match supply {
        Supply::Values(values) => Ok(run_until(parsed.body(), &values_of(parsed, values)?, stop)?),
        Supply::Types => Ok(check_until(parsed.body(), &types_of(parsed)?, stop)?),
    }
}

/// The check of `parsed`, and the type at each place, ended by `stop`.
pub fn check_seen_parsed_until(
    parsed: &Parsed,
    stop: &Stop,
) -> Result<(Outcome, Seen), SupplyError> {
    Ok(check_seen_until(parsed.body(), &types_of(parsed)?, stop)?)
}

/// `evaluate_parsed`, and the value at each place, or for `Types` the type.
pub fn evaluate_seen(parsed: &Parsed, supply: Supply) -> Result<(Outcome, Seen), SupplyError> {
    match supply {
        Supply::Values(values) => Ok(run_seen(parsed.body(), &values_of(parsed, values)?)?),
        Supply::Types => Ok(check_seen(parsed.body(), &types_of(parsed)?)?),
    }
}

/// What a run is given, outermost first: what the program reads from around it, then the
/// record of the values of its givens, one per field in order.
fn values_of(parsed: &Parsed, values: &[Value]) -> Result<Vec<Value>, SupplyError> {
    if values.len() != parsed.givens.len() {
        return Err(SupplyError::Count {
            expected: parsed.givens.len(),
            supplied: values.len(),
        });
    }
    let fields = parsed.givens.iter().zip(values);
    let fields: Vec<(String, Value)> = fields
        .map(|(given, value)| (given.label.clone(), value.clone()))
        .collect();
    Ok(parsed.around().chain(givens_record(&fields)?).collect())
}

/// What a check is given, outermost first: what the program reads from around it as it is,
/// then the type of the record of its givens.
fn types_of(parsed: &Parsed) -> Result<Vec<CheckGiven>, SupplyError> {
    let fields: Vec<(String, Value)> = parsed
        .givens
        .iter()
        .map(|given| (given.label.clone(), given.type_of.clone()))
        .collect();
    let around = parsed.around().map(CheckGiven::Value);
    Ok(around
        .chain(givens_record(&fields)?.map(CheckGiven::Type))
        .collect())
}

/// The record of `fields`, when there are any.
fn givens_record(fields: &[(String, Value)]) -> Result<Option<Value>, SupplyError> {
    if fields.is_empty() {
        return Ok(None);
    }
    record(fields).map(Some).map_err(SupplyError::Record)
}
