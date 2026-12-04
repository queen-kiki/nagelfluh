//! Signals tabulated per track, and a filter from a host module.

use nagelfluh::{
    environment::Environment,
    eval::TABLE_RATE,
    parse::parse_in,
    scene::lower,
    scene::{Track, compile},
};
use nagelfluh_module::{
    ColourRole, Constant, Control, Declaration, Kind, Module, Parameter, Realisations,
    TrackComputation, Type,
};
use std::sync::Arc;

/// Relative to the height of the step: float rounding over a table.
const SAMPLE_TOLERANCE: f32 = 0.01;
/// Rounding of the interpolated table read.
const READ_TOLERANCE: f32 = 1e-4;
const STEP_TIME: f32 = 0.5;

fn track() -> Track {
    Track {
        features: vec!["bass".into()],
        duration_seconds: 3.0,
    }
}

/// 0 before `STEP_TIME`, 1 after.
fn step(_: &str, time: f32) -> f32 {
    if time >= STEP_TIME { 1.0 } else { 0.0 }
}

/// The value of a frame-only scene at `time`.
fn value_at(src: &str, time: f32) -> f32 {
    let residual = compile(src, &track()).unwrap_or_else(|e| panic!("{}", e.render(src)));
    let tables = residual.tabulate(&track(), &step).unwrap();
    residual.distance([0.0; 3], time, &step, &tables)
}

#[test]
fn a_smoothed_step_reaches_1_minus_1_over_e_after_its_time_constant() {
    for seconds in [0.05, 0.2, 0.25] {
        let src = format!("smooth {seconds:?} bass t");
        assert_eq!(value_at(&src, STEP_TIME - 0.1), 0.0);
        let got = value_at(&src, STEP_TIME + seconds);
        // The step enters at a table sample, so the response leads by at most one sample.
        let response = |t: f32| 1.0 - (-t / seconds).exp();
        let (low, high) = (response(seconds), response(seconds + 1.0 / TABLE_RATE));
        let fits = (low - READ_TOLERANCE..=high + READ_TOLERANCE).contains(&got);
        assert!(fits, "{seconds} s: {got} outside {low}..{high}");
        assert!(value_at(&src, STEP_TIME + 10.0 * seconds) > 0.99);
    }
}

#[test]
fn an_envelope_rises_with_its_attack_and_falls_with_its_release() {
    let rise = value_at("envelope 0.01 1.0 bass t", STEP_TIME + 0.05);
    assert!(rise > 0.99, "{rise}");
    // A pulse of 0.1 s, then a slow release.
    let pulse = |_: &str, t: f32| {
        if (STEP_TIME..STEP_TIME + 0.1).contains(&t) {
            1.0
        } else {
            0.0
        }
    };
    let residual = compile("envelope 0.01 1.0 bass t", &track()).unwrap();
    let tables = residual.tabulate(&track(), &pulse).unwrap();
    let after = residual.distance([0.0; 3], STEP_TIME + 0.1 + 1.0, &pulse, &tables);
    assert!(
        (after - (-1.0_f32).exp()).abs() < 2.0 * SAMPLE_TOLERANCE,
        "{after}"
    );
}

#[test]
fn a_signal_may_be_any_function_of_time_and_filters_nest() {
    let twice = value_at("smooth 0.01 (s => 2.0 * bass s) t", STEP_TIME + 1.0);
    assert!((twice - 2.0).abs() < SAMPLE_TOLERANCE);
    let nested = value_at("smooth 0.01 (smooth 0.01 bass) t", STEP_TIME + 1.0);
    assert!((nested - 1.0).abs() < SAMPLE_TOLERANCE);
}

#[test]
fn tables_are_sampled_at_the_table_rate() {
    let residual = compile("smooth 0.1 bass t", &track()).unwrap();
    let tables = residual.tabulate(&track(), &step).unwrap();
    assert_eq!(tables.values[0].len(), (3.0 * TABLE_RATE) as usize + 1);
}

#[test]
fn a_signal_must_not_read_the_frame_time() {
    assert!(compile("smooth 0.1 (s => bass t) t", &track()).is_err());
}

/// A module with the filter `hold`, which passes its signal through.
fn hold() -> Module {
    let signal = Type::function(Type::num(1), Type::num(1));
    let constant = Constant {
        parameters: vec![Parameter {
            name: "signal".into(),
            ty: signal.clone(),
            control: Control::default(),
        }],
        result: signal,
        typing: None,
        componentwise: false,
        realisations: Realisations {
            track: Some(TrackComputation {
                compute: Arc::new(|a| Ok(a[0].clone())),
            }),
            ..Realisations::default()
        },
    };
    let declaration = Declaration {
        name: "hold".into(),
        kind: Kind::Constant(constant),
        tooltip: None,
        colour: ColourRole::Signal,
    };
    Module {
        name: "holding".into(),
        requires: vec![],
        declarations: vec![declaration],
    }
}

#[test]
fn a_host_filter_is_tabulated() {
    let environment = Environment::with_modules(vec![hold()], &["bass".into()]).unwrap();
    let residual = lower(&parse_in("hold bass t", &environment).unwrap().unwrap()).unwrap();
    let tables = residual.tabulate(&track(), &step).unwrap();
    assert_eq!(
        residual.distance([0.0; 3], STEP_TIME + 0.2, &step, &tables),
        1.0
    );
}
