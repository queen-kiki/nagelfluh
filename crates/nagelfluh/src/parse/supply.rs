//! Running a parsed program with its givens supplied as values (`run`) or as types (`check`).

use crate::kernel::{EvalError, Ran, Seen, Term, check, check_seen, evaluate, run, run_seen};

use super::{Parsed, Span};

/// How the givens of a program are supplied.
pub enum Supply<'a> {
    /// One value per given, in order.
    Values(&'a [Term]),
    /// The types of the givens: the run is a check, its value a type of the program's.
    Types,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum SupplyError {
    #[error("{supplied} values for {expected} givens")]
    Count { expected: usize, supplied: usize },
    #[error("type of the given: {error}")]
    Type { span: Span, error: EvalError },
}

/// `parsed` run with its givens supplied by `supply`. For `Types` the value is the checked type.
pub fn evaluate_parsed(parsed: &Parsed, supply: Supply) -> Result<Ran, SupplyError> {
    match supply {
        Supply::Values(values) if values.len() != parsed.givens.len() => Err(SupplyError::Count {
            expected: parsed.givens.len(),
            supplied: values.len(),
        }),
        Supply::Values(values) => Ok(run(&parsed.program, values)),
        Supply::Types => {
            let checked = check(&parsed.program, &types(parsed)?);
            Ok(Ran {
                value: checked.type_of_result,
                findings: checked.findings,
            })
        }
    }
}

/// `evaluate_parsed`, and the value at each place, or for `Types` the type.
pub fn evaluate_seen(parsed: &Parsed, supply: Supply) -> Result<(Ran, Seen), SupplyError> {
    match supply {
        Supply::Values(values) if values.len() != parsed.givens.len() => Err(SupplyError::Count {
            expected: parsed.givens.len(),
            supplied: values.len(),
        }),
        Supply::Values(values) => Ok(run_seen(&parsed.program, values)),
        Supply::Types => {
            let (checked, seen) = check_seen(&parsed.program, &types(parsed)?);
            let ran = Ran {
                value: checked.type_of_result,
                findings: checked.findings,
            };
            Ok((ran, seen))
        }
    }
}

fn types(parsed: &Parsed) -> Result<Vec<Term>, SupplyError> {
    parsed
        .givens
        .iter()
        .map(|given| {
            evaluate(&given.type_of, &[]).map_err(|error| SupplyError::Type {
                span: given.span.clone(),
                error,
            })
        })
        .collect()
}
