//! What the tests share: a source text run or checked through the surface, and what it gives
//! as text. Knows nothing of what a test states about it.

#![allow(dead_code)] // each test target uses a part of this

pub mod native;

use nagelfluh::{
    host::Host,
    parse::{
        Parsed, Supply, core_environment, evaluate_parsed, parse_file, parse_term, print,
        print_type,
    },
};
use nagelfluh_core::{
    data::{Data, Leaf, Token},
    findings::FindingKind,
    run::Outcome,
    value::Value,
};

/// The number `x` on level 0, as a value.
pub fn number(x: f64) -> Value {
    Value::known(Data::leaf(&Leaf::new(Token::number(x), 0)))
}

/// `source`, a term, parsed in the core's environment.
pub fn term(source: &str) -> Parsed {
    parse_term(source, &core_environment()).unwrap_or_else(|errors| panic!("{source}: {errors:?}"))
}

/// `source`, a file, parsed with the standard library.
pub fn file(source: &str) -> Parsed {
    let host = Host::new().with_std();
    parse_file(source, &core_environment(), &host)
        .unwrap_or_else(|errors| panic!("{source}: {errors:?}"))
}

/// `parsed` run without givens.
pub fn ran(parsed: &Parsed) -> Outcome {
    evaluate_parsed(parsed, Supply::Values(&[])).expect("the run ends")
}

/// `parsed` checked.
pub fn checked(parsed: &Parsed) -> Outcome {
    evaluate_parsed(parsed, Supply::Types).expect("the check ends")
}

/// The term `source` run: its value as it prints, and the kinds of its findings.
pub fn value_of(source: &str) -> (String, Vec<FindingKind>) {
    let outcome = ran(&term(source));
    (print(&outcome.value), kinds(&outcome))
}

/// The term `source` checked: its type as it prints, and the kinds of its findings.
pub fn type_of(source: &str) -> (String, Vec<FindingKind>) {
    let outcome = checked(&term(source));
    (print_type(&outcome.value), kinds(&outcome))
}

pub fn kinds(outcome: &Outcome) -> Vec<FindingKind> {
    outcome
        .findings
        .iter()
        .map(|finding| finding.kind)
        .collect()
}
