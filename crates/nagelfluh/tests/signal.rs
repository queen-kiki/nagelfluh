//! Features and filters: signals tabulated over a track and read per frame, the findings of a
//! filter at their places, and staging with features, filters and knobs: the residual program
//! on the CPU equals the scene computed directly in Rust.

use nagelfluh::{
    eval::{Inputs, TABLE_RATE},
    host::Host,
    kernel::{Finding, FindingKind},
    modules::{scene, track},
    parse::Parsed,
    residual::Residual,
    scene::{CompileError, compile, sources_of},
};
use proptest::prelude::*;

/// Relative to the height of the step: float rounding over a table.
const SAMPLE_TOLERANCE: f32 = 0.01;
/// Rounding of the interpolated table read.
const READ_TOLERANCE: f32 = 1e-4;
/// The residual program in f32 against the direct computation in f32.
const STAGING_TOLERANCE: f32 = 1e-4;
const STEP_TIME: f32 = 0.5;
const DURATION: f32 = 3.0;
const CASES: u32 = 64;

const INPUTS: &str = "use math;\nuse track;\nin = given (p: (Num, Num, Num), t: Num);\nsin = math.sin;\ncos = math.cos;\nmin = math.min;\nmax = math.max;\nclamp = math.clamp;\nlength = math.length;\nsmooth = track.smooth;\nenvelope = track.envelope;\nbass = track.bass;\n";

fn try_scene(body: &str) -> Result<Residual, CompileError> {
    let source = format!("{INPUTS}{body}");
    compile(&source, &sources_of(&scene::module()), &host()).map(|c| c.residual)
}

fn scene(body: &str) -> Residual {
    try_scene(body).unwrap_or_else(|e| panic!("{}", e.render(&format!("{INPUTS}{body}"))))
}

/// 0 before `STEP_TIME`, 1 after.
fn step(_: &str, time: f32) -> f32 {
    if time >= STEP_TIME { 1.0 } else { 0.0 }
}

/// The value of a scene at `time` on the track `feature`, with `knobs`.
fn value_with(
    residual: &Residual,
    feature: &dyn Fn(&str, f32) -> f32,
    knobs: &[f32],
    time: f32,
) -> f32 {
    let tables = residual.tabulate(DURATION, feature, knobs);
    let givens = scene::givens([0.0; 3], time);
    let inputs = Inputs {
        givens: &givens,
        features: feature,
        tables: &tables,
        knobs,
    };
    residual.distance_with(&inputs)
}

fn value_at(body: &str, time: f32) -> f32 {
    value_with(&scene(body), &step, &[], time)
}

#[test]
fn a_smoothed_step_reaches_1_minus_1_over_e_after_its_time_constant() {
    for seconds in [0.05, 0.2, 0.25] {
        let body = format!("provide smooth {seconds:?} bass in.t");
        assert_eq!(value_at(&body, STEP_TIME - 0.1), 0.0);
        let got = value_at(&body, STEP_TIME + seconds);
        // The step enters at a table sample, so the response leads by at most one sample.
        let response = |t: f32| 1.0 - (-t / seconds).exp();
        let (low, high) = (response(seconds), response(seconds + 1.0 / TABLE_RATE));
        let fits = (low - READ_TOLERANCE..=high + READ_TOLERANCE).contains(&got);
        assert!(fits, "{seconds} s: {got} outside {low}..{high}");
        assert!(value_at(&body, STEP_TIME + 10.0 * seconds) > 0.99);
    }
}

#[test]
fn an_envelope_rises_with_its_attack_and_falls_with_its_release() {
    let body = "provide envelope 0.01 1.0 bass in.t";
    let rise = value_at(body, STEP_TIME + 0.05);
    assert!(rise > 0.99, "{rise}");
    // A pulse of 0.1 s, then a slow release.
    let pulse = |_: &str, t: f32| {
        if (STEP_TIME..STEP_TIME + 0.1).contains(&t) {
            1.0
        } else {
            0.0
        }
    };
    let after = value_with(&scene(body), &pulse, &[], STEP_TIME + 0.1 + 1.0);
    let want = (-1.0_f32).exp();
    assert!((after - want).abs() < 2.0 * SAMPLE_TOLERANCE, "{after}");
}

#[test]
fn a_signal_may_be_any_function_of_time_and_filters_nest() {
    let twice = value_at(
        "provide smooth 0.01 (s => 2.0 * bass s) in.t",
        STEP_TIME + 1.0,
    );
    assert!((twice - 2.0).abs() < SAMPLE_TOLERANCE, "{twice}");
    let nested = scene("provide smooth 0.01 (smooth 0.01 bass) in.t");
    assert_eq!(nested.signals.len(), 2);
    let got = value_with(&nested, &step, &[], STEP_TIME + 1.0);
    assert!((got - 1.0).abs() < SAMPLE_TOLERANCE, "{got}");
}

#[test]
fn tables_are_sampled_at_the_table_rate() {
    let residual = scene("provide smooth 0.1 bass in.t");
    let tables = residual.tabulate(DURATION, &step, &[]);
    assert_eq!(tables.values[0].len(), (DURATION * TABLE_RATE) as usize + 1);
}

#[test]
fn a_filter_on_types_is_num() {
    // The check runs the filter on `Num`; a scene of it compiles without findings.
    let compiled = compile(
        &format!("{INPUTS}provide smooth 0.1 (s => 2.0 * bass s) in.t"),
        &sources_of(&scene::module()),
        &host(),
    )
    .unwrap();
    assert!(compiled.findings.is_empty(), "{:?}", compiled.findings);
}

/// The findings of a scene that does not compile, each with the text it is at.
fn findings(body: &str) -> Vec<(FindingKind, String)> {
    let source = format!("{INPUTS}{body}");
    let Err(CompileError::Check { parsed, findings }) = try_scene(body) else {
        panic!("{body} is not a check error");
    };
    at_text(&source, &parsed, &findings)
}

fn at_text(source: &str, parsed: &Parsed, findings: &[Finding]) -> Vec<(FindingKind, String)> {
    findings
        .iter()
        .map(|f| {
            let span = f.place.and_then(|p| parsed.span(p)).unwrap_or(0..0);
            (f.kind.clone(), source[span].to_owned())
        })
        .collect()
}

#[test]
fn a_parameter_that_depends_on_an_input_is_an_error_at_the_filter() {
    let found = findings("provide smooth in.t bass in.t");
    assert_eq!(
        found,
        [(
            FindingKind::ParameterNotKnown,
            "smooth in.t bass in.t".into()
        )]
    );
}

#[test]
fn a_signal_that_is_not_one_number_is_an_error_at_the_filter() {
    let found = findings("provide smooth 0.1 (s => (s, s)) in.t");
    assert_eq!(
        found,
        [(
            FindingKind::NotOneNumber,
            "smooth 0.1 (s => (s, s)) in.t".into()
        )]
    );
}

/// The synthetic feature of the staging property.
fn bass(time: f32) -> f32 {
    0.5 + 0.5 * (3.0 * time).sin()
}

/// `smooth seconds bass` at `time`, computed directly: the one-pole filter over samples at the
/// table rate, read with linear interpolation.
fn smoothed(seconds: f32, time: f32) -> f32 {
    let step = 1.0 / TABLE_RATE;
    let samples = (DURATION * TABLE_RATE).ceil() as usize + 1;
    let mut level = bass(0.0);
    let table: Vec<f32> = (0..samples)
        .map(|k| {
            let x = bass(k as f32 * step);
            level += (x - level) * (1.0 - (-step / seconds).exp());
            level
        })
        .collect();
    let position = (time / step).clamp(0.0, (samples - 1) as f32);
    let below = position.floor() as usize;
    let above = (below + 1).min(samples - 1);
    table[below] + (table[above] - table[below]) * (position - below as f32)
}

const STAGED: &str = "
    k = knob 0.7;
    s = smooth 0.2 bass in.t;
    provide length in.p - (k + 0.3 * s * sin in.t + 0.1 * bass in.t)";

proptest! {
    #![proptest_config(ProptestConfig::with_cases(CASES))]

    #[test]
    fn staging_with_features_filters_and_knobs_computes_the_scene(
        time in 0.0f32..DURATION,
        knob in 0.0f32..2.0,
        x in -2.0f32..2.0,
    ) {
        let residual = scene(STAGED);
        let feature = |_: &str, t: f32| bass(t);
        let tables = residual.tabulate(DURATION, &feature, &[knob]);
        let givens = scene::givens([x, 1.0, 0.0], time);
        let inputs = Inputs { givens: &givens, features: &feature, tables: &tables, knobs: &[knob] };
        let got = residual.distance_with(&inputs);
        let radius = knob + 0.3 * smoothed(0.2, time) * time.sin() + 0.1 * bass(time);
        let want = (x * x + 1.0).sqrt() - radius;
        prop_assert!((got - want).abs() < STAGING_TOLERANCE, "{} want {}", got, want);
    }
}

/// The modules scenes here may use: a track with `bass`.
fn host() -> Host {
    Host::new().with_native(track::module(&["bass"])).with_std()
}
