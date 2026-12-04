//! The mandelbulb of `tests/fixtures/mandelbulb.nf` against a direct Rust implementation of the
//! same distance estimator. The fixture is a copy of the scene, so the scene can change.
//!
//! The literal count of 8 unrolls. The tests also replace it by 1, and by a count that is not
//! known at checking, which lowers to a loop.

use nagelfluh::{
    residual::{Op, Residual},
    scene::{Track, compile},
    wgsl::emit,
};

/// CPU evaluation in f32 against the Rust implementation in f32: they compute in a different
/// order, so they agree to this much, relative to the distance.
const MANDELBULB_TOLERANCE: f32 = 1e-4;

const SOURCE: &str = include_str!("fixtures/mandelbulb.nf");
const LITERAL_COUNT: &str = "iterations = 8;";

/// A constant band level in dB, so its smoothing is the same constant: halfway between -70 and
/// -30 dB, so the power is 6 + 4 * 0.5.
const BAND_DECIBELS: f32 = -50.0;
const POWER: f32 = 8.0;
const BAILOUT: f32 = 2.0;

fn features(_: &str, _: f32) -> f32 {
    BAND_DECIBELS
}

fn track() -> Track {
    Track {
        features: vec!["mel_2".into()],
        duration_seconds: 1.0,
    }
}

fn with_count(count: &str) -> Residual {
    assert!(SOURCE.contains(LITERAL_COUNT));
    let src = SOURCE.replace(LITERAL_COUNT, &format!("iterations = {count};"));
    compile(&src, &track()).unwrap_or_else(|e| panic!("{}", e.render(&src)))
}

/// The same estimator, written directly: the state is kept once past the bailout.
fn reference(p: [f32; 3], iterations: usize) -> f32 {
    let (mut z, mut dr) = (p, 1.0_f32);
    for _ in 0..iterations {
        let r = (z[0] * z[0] + z[1] * z[1] + z[2] * z[2]).sqrt();
        if r >= BAILOUT {
            break;
        }
        let theta = (z[2] / r).acos() * POWER;
        let phi = z[1].atan2(z[0]) * POWER;
        let zr = r.powf(POWER);
        dr = r.powf(POWER - 1.0) * POWER * dr + 1.0;
        let direction = [
            theta.sin() * phi.cos(),
            phi.sin() * theta.sin(),
            theta.cos(),
        ];
        z = [0, 1, 2].map(|i| zr * direction[i] + p[i]);
    }
    let r = (z[0] * z[0] + z[1] * z[1] + z[2] * z[2]).sqrt();
    0.5 * r.ln() * r / dr
}

const POINTS: [[f32; 3]; 5] = [
    [1.5, 0.0, 0.0],
    [0.0, 1.2, 0.3],
    [0.6, 0.6, 0.6],
    [-0.9, 0.2, -0.4],
    [0.3, -1.1, 0.8],
];

fn agrees(residual: &Residual, iterations: usize) {
    let tables = residual.tabulate(&track(), &features).unwrap();
    for point in POINTS {
        let got = residual.distance(point, 0.5, &features, &tables);
        let want = reference(point, iterations);
        let error = (got - want).abs() / want.abs().max(1.0);
        assert!(error < MANDELBULB_TOLERANCE, "{point:?}: {got} want {want}");
    }
}

fn validate(residual: &Residual) -> String {
    let shader = emit(residual, "distance_to_scene", "Scene").unwrap();
    let module = format!(
        "{}\n@group(0) @binding(0) var<uniform> scene_uniforms: Scene;\n\
         @fragment fn main(@builtin(position) q: vec4<f32>) -> @location(0) vec4<f32> {{\n\
         return vec4<f32>(distance_to_scene(q.xyz, scene_uniforms));\n}}\n",
        shader.text
    );
    let parsed = naga::front::wgsl::parse_str(&module)
        .unwrap_or_else(|e| panic!("{}", e.emit_to_string(&module)));
    naga::valid::Validator::new(
        naga::valid::ValidationFlags::all(),
        naga::valid::Capabilities::all(),
    )
    .validate(&parsed)
    .unwrap_or_else(|e| panic!("{}", e.emit_to_string(&module)));
    shader.text
}

#[test]
fn one_unrolled_step_agrees_and_validates() {
    let residual = with_count("1");
    assert!(
        residual
            .program
            .nodes
            .iter()
            .all(|n| !matches!(n.op, Op::Iterate(_)))
    );
    agrees(&residual, 1);
    validate(&residual);
}

#[test]
fn eight_unrolled_steps_agree_and_validate() {
    let residual = with_count("8");
    assert!(
        residual
            .program
            .nodes
            .iter()
            .all(|n| !matches!(n.op, Op::Iterate(_)))
    );
    agrees(&residual, 8);
    validate(&residual);
}

#[test]
fn eight_steps_as_a_loop_agree_and_validate() {
    // `0.0 * t` is not folded, so the count is a frame-stage value and the iterate a loop.
    let residual = with_count("count (8.0 + 0.0 * t)");
    assert!(
        residual
            .program
            .nodes
            .iter()
            .any(|n| matches!(n.op, Op::Iterate(_)))
    );
    agrees(&residual, 8);
    let text = validate(&residual);
    assert!(text.contains("l0_i < l0_count"));
}

#[test]
fn power_follows_the_smoothed_feature() {
    let residual = with_count("1");
    let rising = |_: &str, time: f32| if time < 0.5 { -70.0 } else { -30.0 };
    let tables = residual.tabulate(&track(), &rising).unwrap();
    let early = residual.distance(POINTS[2], 0.4, &rising, &tables);
    let late = residual.distance(POINTS[2], 1.0, &rising, &tables);
    assert_ne!(early, late);
}
