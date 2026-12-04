//! Programs whose work is large: compile time stays near linear in the work, and nested loops
//! do not overflow the stack.

use std::time::{Duration, Instant};

use nagelfluh::{
    host::Host,
    kernel::MAX_UNROLL,
    modules::scene,
    scene::{compile, sources_of},
};

/// A chain of definitions this long compiles within `CHAIN_BUDGET`.
const CHAIN_LENGTH: usize = 2000;
const CHAIN_BUDGET: Duration = Duration::from_secs(5);
/// A loop unrolled `MAX_UNROLL` times compiles within this.
const UNROLL_BUDGET: Duration = Duration::from_secs(1);
/// Steps of each of two nested unrolled loops: five applications per inner step, within
/// `MAX_UNROLLED_APPLICATIONS`.
const NESTED_STEPS: usize = 100;

const INPUTS: &str = "in = given (p: (Num, Num, Num), t: Num);\n";

fn compiles(source: &str) -> Duration {
    let started = Instant::now();
    if let Err(e) = compile(source, &sources_of(&scene::module()), &host()) {
        panic!("{}", e.render(source));
    }
    started.elapsed()
}

#[test]
fn a_deep_chain_of_definitions_compiles() {
    let chain: String = (1..CHAIN_LENGTH)
        .map(|i| format!("d{i} = d{} * 0.5 + in.p.1;\n", i - 1))
        .collect();
    let source = format!(
        "in = given (p: (Num, Num, Num), t: Num);\nd0 = in.p.0;\n{chain}provide d{}",
        CHAIN_LENGTH - 1
    );
    let took = compiles(&source);
    eprintln!("chain of {CHAIN_LENGTH}: {took:?}");
    assert!(took < CHAIN_BUDGET, "{took:?}");
}

#[test]
fn a_long_unrolled_loop_compiles_quickly() {
    let source =
        format!("{INPUTS}provide iterate {MAX_UNROLL}.0 ((x :: Num) => x * 0.5 + in.p.1) in.p.0");
    let took = compiles(&source);
    eprintln!("iterate {MAX_UNROLL}: {took:?}");
    assert!(took < UNROLL_BUDGET, "{took:?}");
}

#[test]
fn nested_loops_compile_without_overflowing() {
    let n = NESTED_STEPS;
    let source = format!(
        "{INPUTS}provide iterate {n}.0 ((y :: Num) => iterate {n}.0 ((x :: Num) => x * 0.5 + y) y) in.p.0"
    );
    let took = compiles(&source);
    eprintln!("iterate {n} by {n}: {took:?}");
}

/// No modules.
fn host() -> Host {
    Host::new()
}
