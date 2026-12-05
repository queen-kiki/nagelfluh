//! Programs whose work is large: a long chain of definitions is checked and run in time near
//! linear in its length, and a fold over the longest `nat` runs quickly without overflowing the
//! stack.

use std::time::{Duration, Instant};

use nagelfluh::{
    host::Host,
    kernel::{MAX_UNROLL, Term, num_type, number},
    parse::{Parsed, Supply, core_environment, evaluate_parsed, parse_file},
};

/// A chain of definitions this long is checked and run within `CHAIN_BUDGET`.
const CHAIN_LENGTH: usize = 2000;
const CHAIN_BUDGET: Duration = Duration::from_secs(5);
/// A fold over `nat MAX_UNROLL` runs within this.
const FOLD_BUDGET: Duration = Duration::from_secs(1);

fn parsed(source: &str) -> Parsed {
    parse_file(source, &core_environment(), &Host::new()).unwrap()
}

/// The value of `source`, which has no givens.
fn value(source: &str) -> Term {
    let ran = evaluate_parsed(&parsed(source), Supply::Values(&[])).unwrap();
    ran.value.unwrap()
}

#[test]
fn a_deep_chain_of_definitions_is_checked_and_run() {
    let chain: String = (1..CHAIN_LENGTH)
        .map(|i| format!("d{i} = d{} * 0.5 + 1;\n", i - 1))
        .collect();
    let source = format!(
        "in = given (x: Num);\nd0 = in.x;\n{chain}provide d{}",
        CHAIN_LENGTH - 1
    );
    let started = Instant::now();
    let parsed = parsed(&source);
    let checked = evaluate_parsed(&parsed, Supply::Types).unwrap();
    let ran = evaluate_parsed(&parsed, Supply::Values(&[number(2.0, 0)])).unwrap();
    let took = started.elapsed();
    eprintln!("chain of {CHAIN_LENGTH}: {took:?}");
    assert!(checked.findings.is_empty(), "{:?}", checked.findings);
    assert_eq!(checked.value, Some(num_type(1)));
    assert_eq!(ran.value, Some(number(2.0, 0)));
    assert!(took < CHAIN_BUDGET, "{took:?}");
}

#[test]
fn a_fold_over_the_longest_nat_runs_quickly() {
    let started = Instant::now();
    let folded = value(&format!("provide fold (x => {{x}}) (nat {MAX_UNROLL})"));
    let took = started.elapsed();
    eprintln!("fold over nat {MAX_UNROLL}: {took:?}");
    assert_eq!(folded, value(&format!("provide nat {MAX_UNROLL}")));
    assert!(took < FOLD_BUDGET, "{took:?}");
}
