//! One number, as the shader computes it: the kernel folds arithmetic on known numbers in f32,
//! so an expression's value is bit for bit that of the same expression computed with Rust's f32
//! functions. Constants written in the program are f32 too.

use nagelfluh::{
    host::Host,
    kernel::{Literal, Number, number},
    parse::{Supply, core_environment, evaluate_parsed, parse_file},
};

/// The times the expressions are evaluated at.
const TIMES: [f32; 4] = [0.0, 0.37, 1.9, 61.25];

/// An expression of `in.t`, and the same expression in Rust's f32.
type Case = (&'static str, fn(f32) -> f32);

const CASES: [Case; 10] = [
    ("math.sin (in.t * 1.3) + 0.1", |t| (t * 1.3).sin() + 0.1),
    ("math.cos (0.7 * in.t) * 0.31", |t| (0.7 * t).cos() * 0.31),
    ("math.sqrt (in.t + 0.2) / 3.0", |t| (t + 0.2).sqrt() / 3.0),
    ("math.exp (0.1 * in.t) - 1.0", |t| (0.1 * t).exp() - 1.0),
    ("math.log (in.t + 1.1)", |t| (t + 1.1).ln()),
    ("math.pow (in.t + 0.5) 1.7", |t| (t + 0.5).powf(1.7)),
    ("math.atan2 (in.t - 1.0) 0.3", |t| (t - 1.0).atan2(0.3)),
    // A constant folded before it meets the frame-stage input.
    ("math.sin 0.7 * 1.3 + in.t", |t| 0.7_f32.sin() * 1.3 + t),
    ("math.length (in.t, 0.25 * in.t, 0.1)", |t| {
        (t * t + (0.25 * t) * (0.25 * t) + 0.1 * 0.1).sqrt()
    }),
    ("math.clamp ((in.t * 0.9 + 70.0) / 40.0) 0.0 1.0", |t| {
        ((t * 0.9 + 70.0) / 40.0).clamp(0.0, 1.0)
    }),
];

#[test]
fn folded_arithmetic_is_its_f32_value_bit_for_bit() {
    let host = Host::new().with_std();
    for (expression, want) in CASES {
        let source = format!("use math;\nin = given (t: Num);\nprovide {expression}");
        let parsed = parse_file(&source, &core_environment(), &host).unwrap();
        for time in TIMES {
            let time_value = number(f64::from(time), 0);
            let ran = evaluate_parsed(&parsed, Supply::Values(&[time_value])).unwrap();
            let value = ran
                .value
                .unwrap_or_else(|| panic!("{expression}: no value"));
            let got = value.get::<Literal<Number>>().unwrap().0.value.0;
            let want = f64::from(want(time));
            assert_eq!(
                got.to_bits(),
                want.to_bits(),
                "{expression} at {time}: {got} want {want}"
            );
        }
    }
}
