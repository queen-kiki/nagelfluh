//! Programs whose work is large: compile time stays near linear in the work.

use std::time::{Duration, Instant};

use nagelfluh::{
    modules::scene,
    scene::{compile, sources_of},
};

/// A chain of definitions this long compiles within `CHAIN_BUDGET`.
const CHAIN_LENGTH: usize = 2000;
const CHAIN_BUDGET: Duration = Duration::from_secs(5);

fn compiles(source: &str) -> Duration {
    let started = Instant::now();
    if let Err(e) = compile(source, &sources_of(&scene::module())) {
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
