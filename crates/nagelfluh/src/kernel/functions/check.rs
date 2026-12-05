//! Checking a program (SPEC section 13, [13.8]): its `up` run on the types of its givens gives a
//! type of its value, and the run records where arguments did not fit (`findings.rs`). An
//! ordinary run on values records the same way, so the two can be compared. Knows programs, the
//! evaluator and findings; no kind of atom.

use crate::kernel::{
    evaluation::evaluate,
    findings::{Finding, Parameter, Seen, recording, recording_seen},
    lift::lower_normal_form,
    program::Program,
    term::Term,
};

/// What checking a program gave: a type of its value, `None` when checking stopped (the
/// findings then hold the error), and the findings at its places.
#[derive(Debug, Clone, PartialEq)]
pub struct Checked {
    pub type_of_result: Option<Term>,
    pub findings: Vec<Finding>,
}

/// What running a program on values gave: its value, `None` when the run stopped, and the
/// findings at its places.
#[derive(Debug, Clone, PartialEq)]
pub struct Ran {
    pub value: Option<Term>,
    pub findings: Vec<Finding>,
}

/// Checks `program` with `types_of_givens` for its free variables, innermost last: `up program`
/// run on them. No finding: every run on values of those types reports nothing. No error or
/// warning: no such run reports an error. A warning: some such values are not taken. A note:
/// the kernel could not tell here; nothing follows from it.
pub fn check(program: &Program, types_of_givens: &[Term]) -> Checked {
    let Ran { value, findings } = run(&program.up(), types_of_givens);
    Checked {
        type_of_result: value,
        findings: findings.into_iter().map(domain_as_written).collect(),
    }
}

/// `check`, and the type at each place: of a place inside a function, the sum of the types it
/// had where the function was applied and of its type on the type of the parameter.
pub fn check_seen(program: &Program, types_of_givens: &[Term]) -> (Checked, Seen) {
    let up = program.up();
    let (value, findings, seen) =
        recording_seen(|| evaluate(&up, types_of_givens), Parameter::TypeOfDomain);
    let checked = Checked {
        type_of_result: value,
        findings: findings.into_iter().map(domain_as_written).collect(),
    };
    (checked, seen)
}

/// `finding` of the `up` run with the domain of its misfit one level down, where the program
/// wrote it, and its argument marked a type, which it is. No domain when it has nothing one level
/// down.
fn domain_as_written(mut finding: Finding) -> Finding {
    if let Some(misfit) = &mut finding.misfit {
        misfit.domain = misfit.domain.take().and_then(|d| lower_normal_form(&d));
        misfit.left_is_type = true;
    }
    finding
}

/// Runs `program` with `values` for its free variables, innermost last, recording findings.
/// Where the kernel reaches a limit it goes on with a larger value and records a note.
pub fn run(program: &Program, values: &[Term]) -> Ran {
    let (value, findings) = recording(|| evaluate(program, values));
    Ran { value, findings }
}

/// `run`, and the value at each place: of a place inside a function, the sum of its values
/// where the function was applied, and of a place that does not depend on the parameter its
/// value, applied or not.
pub fn run_seen(program: &Program, values: &[Term]) -> (Ran, Seen) {
    let (value, findings, seen) = recording_seen(|| evaluate(program, values), Parameter::Nothing);
    (Ran { value, findings }, seen)
}
