//! Checking a program (SPEC section 13, [13.8]): its `up` run on the types of its givens gives a
//! type of its value, and the run records where arguments did not fit (`findings.rs`). An
//! ordinary run on values records the same way, so the two can be compared. Knows programs, the
//! evaluator and findings; no kind of atom.

use crate::kernel::{
    evaluation::evaluate,
    findings::{Finding, recording},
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
        findings,
    }
}

/// Runs `program` with `values` for its free variables, innermost last, recording findings.
/// Where the kernel reaches a limit it goes on with a larger value and records a note.
pub fn run(program: &Program, values: &[Term]) -> Ran {
    let (value, findings) = recording(|| evaluate(program, values));
    Ran { value, findings }
}
