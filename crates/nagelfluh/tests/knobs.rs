//! Knobs: numbers supplied per frame, their written value unless the host overrides it, reaching
//! the shader as uniforms; their controls' settings; as loop counts and filter parameters.

use nagelfluh::{
    eval::Inputs,
    host::Host,
    modules::{scene, track},
    residual::{LowerError, Op, Residual, SignalParameter},
    scene::{CompileError, compile, sources_of},
    wgsl::emit,
};

const INPUTS: &str = "use math;\nuse track;\nin = given (p: (Num, Num, Num), t: Num);\nfloor = math.floor;\ncount = math.count;\nlength = math.length;\nsmooth = track.smooth;\nenvelope = track.envelope;\nbass = track.bass;\n";

fn try_scene(body: &str) -> Result<Residual, CompileError> {
    let source = format!("{INPUTS}{body}");
    compile(&source, &sources_of(&scene::module()), &host()).map(|c| c.residual)
}

fn scene(body: &str) -> Residual {
    try_scene(body).unwrap_or_else(|e| panic!("{}", e.render(&format!("{INPUTS}{body}"))))
}

/// The distance at `point` with the knobs at `knobs`, features 0.
fn distance(residual: &Residual, point: [f32; 3], knobs: &[f32]) -> f32 {
    let givens = scene::givens(point, 0.0);
    let inputs = Inputs {
        knobs,
        ..Inputs::givens(&givens)
    };
    residual.distance_with(&inputs)
}

#[test]
fn a_knob_turned_changes_the_value_and_not_the_wgsl() {
    let body = "radius = knob 0.3 (max: 2.0); provide length in.p - radius";
    let residual = scene(body);
    let [knob] = residual.knobs.as_slice() else {
        panic!("one knob");
    };
    let source = format!("{INPUTS}{body}");
    assert_eq!((knob.value, &source[knob.span.clone()]), (0.3, "0.3"));
    let shader = emit(&residual, "f", "S").unwrap();
    assert_eq!(shader.uniforms.len(), 1);
    let at = |value: f32| {
        let givens = scene::givens([0.0; 3], 0.0);
        let inputs = Inputs {
            knobs: &[value],
            ..Inputs::givens(&givens)
        };
        shader.pack(&residual.frame_with(&inputs))[0]
    };
    assert_eq!((at(0.3), at(1.5)), (0.3, 1.5));
    assert_eq!(distance(&residual, [2.0, 0.0, 0.0], &[]), 1.7);
    assert_eq!(distance(&residual, [2.0, 0.0, 0.0], &[1.5]), 0.5);
    let again = emit(&scene(body), "f", "S").unwrap();
    assert_eq!(again.text, shader.text);
}

#[test]
fn the_settings_of_a_knob_are_its_control() {
    let residual =
        scene("provide knob 0.3 (min: 0.1, max: 0.6, step: 0.01, unit: \"s\", label: \"size\")");
    let control = &residual.knobs[0].control;
    assert_eq!(
        (control.minimum, control.maximum, control.step),
        (Some(0.1), Some(0.6), Some(0.01))
    );
    assert_eq!(
        (control.unit.as_deref(), control.label.as_deref()),
        (Some("s"), Some("size"))
    );
}

#[test]
fn an_unknown_setting_is_an_error() {
    let error = try_scene("provide knob 0.3 (colour: 1.0)").err();
    assert!(
        matches!(
            error,
            Some(CompileError::Lower(LowerError::KnobSetting { .. }))
        ),
        "{error:?}"
    );
}

#[test]
fn a_knob_as_a_loop_count_makes_a_counted_loop() {
    let residual = scene("provide iterate (knob 3.0) ((x :: Num) => x * 2.0) in.p.0");
    let has_loop = residual
        .program
        .nodes
        .iter()
        .any(|n| matches!(n.op, Op::Iterate(_)));
    assert!(has_loop);
    assert_eq!(distance(&residual, [1.0, 0.0, 0.0], &[]), 8.0);
    assert_eq!(distance(&residual, [1.0, 0.0, 0.0], &[4.0]), 16.0);
}

#[test]
fn a_knob_as_a_filter_parameter_is_recorded_with_its_signal() {
    let residual = scene("provide smooth (knob 0.1) bass in.t");
    let [signal] = residual.signals.as_slice() else {
        panic!("one signal");
    };
    assert_eq!(
        signal.parameters,
        [SignalParameter::Knob {
            index: 0,
            value: 0.1
        }]
    );
    assert_eq!(signal.knobs, [0]);
    let step = |_: &str, t: f32| if t >= 0.5 { 1.0 } else { 0.0 };
    let read = |knobs: &[f32]| residual.tabulate(2.0, &step, knobs).read(0, 0.6);
    assert!(read(&[]) > read(&[1.0]));
}

/// The modules scenes here may use: a track with `bass`.
fn host() -> Host {
    Host::new().with_native(track::module(&["bass"])).with_std()
}
