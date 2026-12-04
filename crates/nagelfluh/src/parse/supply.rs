//! Running a parsed program with its givens supplied: as values (`run`), as types (`check`,
//! each given's type program evaluated first), or as unknowns of those types (`unknowns`, then
//! `run`). Knows the kernel's entry points; no syntax.

use crate::kernel::{
    EvalError, Identities, Ran, Term, UnknownError, check, evaluate, run, unknowns,
};

use super::{Parsed, Span};

/// How the givens of a program are supplied.
pub enum Supply<'a> {
    /// One value per given, in order.
    Values(&'a [Term]),
    /// The types of the givens: the run is a check, its value a type of the program's.
    Types,
    /// A fresh unknown of each given's type.
    Unknowns(&'a mut Identities),
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum SupplyError {
    #[error("{supplied} values for {expected} givens")]
    Count { expected: usize, supplied: usize },
    #[error("type of the given: {error}")]
    Type { span: Span, error: EvalError },
    #[error("given: {error}")]
    Unknown { span: Span, error: UnknownError },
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
        Supply::Unknowns(identities) => Ok(run(
            &parsed.program,
            &unknowns_of_givens(parsed, identities)?,
        )),
    }
}

/// A fresh unknown of each given's type, in order: what `Supply::Unknowns` runs the program on.
pub fn unknowns_of_givens(
    parsed: &Parsed,
    identities: &mut Identities,
) -> Result<Vec<Term>, SupplyError> {
    let mut values = Vec::new();
    for (given, type_of) in parsed.givens.iter().zip(types(parsed)?) {
        let value = unknowns(&type_of, identities).map_err(|error| SupplyError::Unknown {
            span: given.span.clone(),
            error,
        })?;
        values.push(value);
    }
    Ok(values)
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
