//! Programs whose work is large: compile time stays near linear in the work, and nested loops
//! neither overflow the stack nor abort.

use std::time::Instant;

use nagelfluh::scene::{Track, compile};

fn compiles(source: &str) -> std::time::Duration {
    let started = Instant::now();
    compile(
        source,
        &Track {
            features: Vec::new(),
            duration_seconds: 10.0,
        },
    )
    .unwrap();
    started.elapsed()
}

#[test]
fn a_long_unrolled_loop_compiles_quickly() {
    let took = compiles("iterate 1024 ((x : Num 1) => x * 0.5 + p.1) p.0");
    eprintln!("iterate 1024 at the pixel stage: {took:?}");
    assert!(took.as_secs_f32() < 1.0, "{took:?}");
}

#[test]
fn nested_loops_compile_without_overflowing() {
    let took = compiles("iterate 100 (y => iterate 100 (x => x * 0.5 + y) y) p.0");
    eprintln!("iterate 100 by 100: {took:?}");
}

#[test]
fn a_deep_chain_of_definitions_compiles() {
    let chain: String = (1..2000)
        .map(|i| format!("d{i} = d{} * 0.5 + p.1;\n", i - 1))
        .collect();
    compiles(&format!("d0 = p.0;\n{chain}d1999"));
}
