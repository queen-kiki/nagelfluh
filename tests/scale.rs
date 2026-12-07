//! Programs whose work is large: a long chain of definitions is checked and run in time near
//! linear in its length, and a fold over the longest chain of `nat` runs quickly without
//! overflowing the stack.

use std::time::{Duration, Instant};

use nagelfluh::{
    host::Host,
    modules::counting::MAX_CHAIN,
    parse::{
        Parsed, Supply, core_environment, evaluate_parsed, main_of, main_type_of, parse_file,
        print, print_type,
    },
};

mod support;

use support::{ran, term};

/// A chain of definitions this long is checked and run within `CHAIN_BUDGET`.
const CHAIN_LENGTH: usize = 2000;
const CHAIN_BUDGET: Duration = Duration::from_secs(5);
/// A fold over `nat MAX_CHAIN` runs within this.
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

#[test]
fn a_deep_chain_of_definitions_is_checked_and_run() {
    let chain: String = (1..CHAIN_LENGTH)
        .map(|i| format!("def d{i} :: Num = (d{}, 1).0;\n", i - 1))
        .collect();
    let source = format!(
        "given in :: (x: Num);\ndef d0 :: Num = in.x;\n{chain}def main :: Num = d{};",
        CHAIN_LENGTH - 1
    );
    let given = ran(&term("(x: 2)")).value;
    let started = Instant::now();
    let parsed = parsed(&source);
    let checked = evaluate_parsed(&parsed, Supply::Types).unwrap();
    let ran = evaluate_parsed(&parsed, Supply::Values(&[given])).unwrap();
    let took = started.elapsed();
    eprintln!("chain of {CHAIN_LENGTH}: {took:?}");
    assert!(checked.findings.is_empty(), "{:?}", checked.findings);
    assert_eq!(
        print_type(&main_type_of(&checked.value).expect("a main")),
        "Num"
    );
    assert_eq!(print(&main_of(&ran.value).expect("a main")), "2");
    assert!(took < CHAIN_BUDGET, "{took:?}");
}

#[test]
fn a_fold_over_the_longest_nat_runs_quickly() {
    let started = Instant::now();
    let folded = value(&format!(
        "def main :: Any = fold (x => x) (nat {MAX_CHAIN});"
    ));
    let took = started.elapsed();
    eprintln!("fold over nat {MAX_CHAIN}: {took:?}");
    assert_eq!(
        folded,
        value(&format!("def main :: Any = nat {MAX_CHAIN};"))
    );
    assert!(took < FOLD_BUDGET, "{took:?}");
}
