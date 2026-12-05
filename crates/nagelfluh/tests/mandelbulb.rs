//! The mandelbulb of `tests/fixtures/mandelbulb.nf` against a direct Rust implementation of the
//! same distance estimator. The fixture is a copy of the scene, so the scene can change.
//!
//! The literal count of 2 unrolls. The tests also replace it by 1 and 8, and by a count that is
//! not known until a frame, which lowers to a loop. The radius follows the smoothed feature
//! `mel_2`; held at -30 dB it maps to 1, and the radius is the reference's.

use nagelfluh::{
    eval::Inputs,
    host::Host,
    modules::{scene, track},
    residual::{Op, Residual},
    scene::{compile, sources_of},
    wgsl::emit,
};

/// CPU evaluation in f32 against the Rust implementation in f32: they compute in a different
/// order, so they agree to this much, relative to the distance.
const MANDELBULB_TOLERANCE: f32 = 1e-4;

const SOURCE: &str = include_str!("fixtures/mandelbulb.nf");
const LITERAL_COUNT: &str = "iterations = 2;";

const POWER: f32 = 6.0;
const BAILOUT: f32 = 4.0;
/// The time the scenes are evaluated at; the count of the loop does not depend on it.
const TIME: f32 = 0.5;
/// The track's length in seconds.
const DURATION: f32 = 6.0;
/// The level of `mel_2` in dB that maps to the full radius.
const LOUD: f32 = -30.0;
const QUIET: f32 = -70.0;

fn loud(_: &str, _: f32) -> f32 {
    LOUD
}

/// The distance at `point` and `time` with the track `feature`.
fn distance(
    residual: &Residual,
    feature: &dyn Fn(&str, f32) -> f32,
    point: [f32; 3],
    time: f32,
) -> f32 {
    let tables = residual.tabulate(DURATION, feature, &[]);
    let givens = scene::givens(point, time);
    let inputs = Inputs {
        givens: &givens,
        features: feature,
        tables: &tables,
        knobs: &[],
    };
    residual.distance_with(&inputs)
}

fn with_count(count: &str) -> Residual {
    assert!(SOURCE.contains(LITERAL_COUNT));
    let src = SOURCE.replace(LITERAL_COUNT, &format!("iterations = {count};"));
    let compiled = compile(&src, &sources_of(&scene::module()), &host());
    compiled
        .unwrap_or_else(|e| panic!("{}", e.render(&src)))
        .residual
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
    for point in POINTS {
        let got = distance(residual, &loud, point, TIME);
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
    // `0.0 * in.t` is not folded, so the count is a frame-stage value and the iterate a loop.
    let residual = with_count("floor (8.0 + 0.0 * in.t)");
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
fn radius_follows_the_smoothed_feature() {
    let residual = with_count("1");
    let rising = |_: &str, time: f32| if time < 0.5 { QUIET } else { LOUD };
    let early = distance(&residual, &rising, POINTS[2], 0.4);
    let late = distance(&residual, &rising, POINTS[2], 5.9);
    assert_ne!(early, late);
    // Long after the rise the smoothed level is loud, and the scene is the reference's.
    let want = reference(POINTS[2], 1);
    assert!((late - want).abs() / want.abs().max(1.0) < MANDELBULB_TOLERANCE);
}

/// The modules scenes here may use: a track with `mel_2`.
fn host() -> Host {
    Host::new()
        .with_native(track::module(&["mel_2"]))
        .with_directory(nagelfluh::modules::DIRECTORY)
}
