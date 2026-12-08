//! Programs whose work is large: a long chain of definitions is checked and run in time near
//! linear in its length, and a fold over a long chain of boxes runs quickly without overflowing
//! the stack.

use std::time::{Duration, Instant};

use nagelfluh::{
    host::Host,
    parse::{
        Parsed, Supply, core_environment, evaluate_parsed, main_of, main_type_of, parse_file,
        parse_term, print, print_type,
    },
};

/// A chain of definitions this long is checked and run within `CHAIN_BUDGET`.
const CHAIN_LENGTH: usize = 2000;
const CHAIN_BUDGET: Duration = Duration::from_secs(5);
/// A fold over a chain of this many boxes runs within `FOLD_BUDGET`.
const FOLD_LENGTH: usize = 1024;
const FOLD_BUDGET: Duration = Duration::from_secs(1);

fn parsed(source: &str) -> Parsed {
    parse_file(source, &core_environment(), &Host::new()).unwrap()
}

/// The value of the `main` of `source`, which has no givens, as it prints.
fn value(source: &str) -> String {
    let ran = evaluate_parsed(&parsed(source), Supply::Values(&[])).unwrap();
    assert!(ran.findings.is_empty(), "{:?}", ran.findings);
    print(&main_of(&ran.value).expect("a main"))
}

/// `NatTree`'s chain of `length` boxes labelled `s` around `z: ()`, as written.
fn chain(length: usize) -> String {
    format!("{}z: (){}", "s: (".repeat(length), ")".repeat(length))
}

#[test]
fn a_deep_chain_of_definitions_is_checked_and_run() {
    let chain: String = (1..CHAIN_LENGTH)
        .map(|i| format!("def d{i} :: Pick = (d{}, #other).0;\n", i - 1))
        .collect();
    let source = format!(
        "def Pick :: Univ@1 = lift (#a | #b);\ngiven in :: (x: Pick);\ndef d0 :: Pick = in.x;\n\
         {chain}def main :: Pick = d{};",
        CHAIN_LENGTH - 1
    );
    let term = parse_term("(x: #b)", &core_environment()).unwrap();
    let given = evaluate_parsed(&term, Supply::Values(&[])).unwrap().value;
    let started = Instant::now();
    let parsed = parsed(&source);
    let checked = evaluate_parsed(&parsed, Supply::Types).unwrap();
    let ran = evaluate_parsed(&parsed, Supply::Values(&[given])).unwrap();
    let took = started.elapsed();
    eprintln!("chain of {CHAIN_LENGTH}: {took:?}");
    assert!(checked.findings.is_empty(), "{:?}", checked.findings);
    assert_eq!(
        print_type(&main_type_of(&checked.value).expect("a main")),
        "#a@1 | #b@1"
    );
    assert_eq!(print(&main_of(&ran.value).expect("a main")), "#b");
    assert!(took < CHAIN_BUDGET, "{took:?}");
}

#[test]
fn a_fold_over_a_long_chain_runs_quickly() {
    let long = chain(FOLD_LENGTH);
    let started = Instant::now();
    let folded = value(&format!("def main :: Atom* = fold (x => x) ({long});"));
    let took = started.elapsed();
    eprintln!("fold over a chain of {FOLD_LENGTH}: {took:?}");
    assert_eq!(folded, value(&format!("def main :: Atom* = {long};")));
    assert!(took < FOLD_BUDGET, "{took:?}");
}
