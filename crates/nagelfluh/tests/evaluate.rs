//! CPU evaluation of residual programs and the stages of their nodes.

use nagelfluh::{
    eval::Tables,
    given::Role,
    residual::{LowerError, Op, Residual, Stage},
    scene::{CompileError, Track, compile},
};

/// Distances computed in f32 agree with the formula to this much.
const TOLERANCE: f32 = 1e-5;

fn track() -> Track {
    Track {
        features: vec!["bass".into(), "treble".into()],
        duration_seconds: 2.0,
    }
}

/// A feature that is `bass` = 2 t and `treble` = 10.
fn features(name: &str, time: f32) -> f32 {
    if name == "bass" { 2.0 * time } else { 10.0 }
}

fn scene(src: &str) -> Residual {
    compile(src, &track()).unwrap_or_else(|e| panic!("{}", e.render(src)))
}

fn distance(residual: &Residual, position: [f32; 3], time: f32) -> f32 {
    let tables = residual.tabulate(&track(), &features);
    residual.distance(position, time, &features, &tables)
}

const SPHERE: &str = "radius = 1.5; length p - radius";

const BOX: &str = "
    b = (1.0, 0.5, 0.25);
    q = abs p - b;
    length (max q 0.0) + min (max q.0 (max q.1 q.2)) 0.0
";

#[test]
fn sphere_distances() {
    let sphere = scene(SPHERE);
    for (position, want) in [
        ([0.0, 0.0, 0.0], -1.5),
        ([3.0, 0.0, 0.0], 1.5),
        ([1.0, 2.0, 2.0], 1.5),
        ([0.0, -1.5, 0.0], 0.0),
    ] {
        let got = distance(&sphere, position, 0.0);
        assert!(
            (got - want).abs() < TOLERANCE,
            "{position:?}: {got} want {want}"
        );
    }
}

#[test]
fn box_distances() {
    let cube = scene(BOX);
    let cases = [
        ([0.0, 0.0, 0.0], -0.25),
        ([2.0, 0.0, 0.0], 1.0),
        ([0.0, 0.0, 1.25], 1.0),
        ([2.0, 1.5, 0.0], 2.0_f32.sqrt()),
        ([0.9, 0.0, 0.0], -0.1),
    ];
    for (position, want) in cases {
        let got = distance(&cube, position, 0.0);
        assert!(
            (got - want).abs() < TOLERANCE,
            "{position:?}: {got} want {want}"
        );
    }
}

#[test]
fn stages_follow_dependencies() {
    let residual = scene("wobble = sin t * bass t; length p - (1.0 + 2.0) - wobble");
    let program = &residual.program;
    let stage_of = |printed: &str| {
        let found = program.nodes.iter().find(|n| describe(n) == printed);
        found.unwrap_or_else(|| panic!("no node {printed}")).stage
    };
    assert_eq!(stage_of("t"), Stage::Frame);
    assert_eq!(stage_of("sin"), Stage::Frame);
    assert_eq!(stage_of("bass"), Stage::Frame);
    assert_eq!(stage_of("mul"), Stage::Frame);
    assert_eq!(stage_of("p.x"), Stage::Pixel);
    assert_eq!(stage_of("length"), Stage::Pixel);
    // `1.0 + 2.0` is folded: no `add` is left, and the only constant is its sum.
    assert!(program.nodes.iter().all(|n| describe(n) != "add"));
    let constants: Vec<String> = program
        .nodes
        .iter()
        .filter(|n| n.stage == Stage::Constant)
        .map(describe)
        .collect();
    assert_eq!(constants, ["3"]);
    assert_eq!(program.nodes[program.result].stage, Stage::Pixel);
    let got = distance(&residual, [3.0, 4.0, 0.0], 0.5);
    let want = 5.0 - 3.0 - 0.5_f32.sin() * 1.0;
    assert!((got - want).abs() < TOLERANCE);
}

#[test]
fn a_filtered_feature_is_a_frame_node_over_a_track_program() {
    let residual = scene("length p - smooth 0.1 bass t");
    let program = &residual.program;
    let filtered = program
        .nodes
        .iter()
        .find(|n| matches!(n.op, Op::Filtered(_)))
        .unwrap();
    assert_eq!(filtered.stage, Stage::Frame);
    let signal = &residual.signals[0].program;
    assert_eq!(signal.nodes[signal.result].stage, Stage::Track);
    assert!(
        signal
            .nodes
            .iter()
            .any(|n| matches!(n.op, Op::Given(Role::SignalTime)))
    );
}

#[test]
fn shared_nodes_are_one_node() {
    // `q` is substituted three times; each component of it is one node.
    let cube = scene(BOX);
    let subs = cube
        .program
        .nodes
        .iter()
        .filter(|n| describe(n) == "sub")
        .count();
    assert_eq!(subs, 3);
}

#[test]
fn errors_point_at_the_source() {
    let lower = |src: &str| match compile(src, &track()) {
        Err(CompileError::Lower(e)) => (e.clone(), e.span().map(|s| src[s].to_string())),
        other => panic!("{src}: {other:?}"),
    };
    let (error, at) = lower("f = x => x; length p - f");
    assert!(matches!(error, LowerError::Function { .. }), "{error}");
    assert_eq!(at.as_deref(), Some("x"));
    let (error, at) = lower("dot p (1.0, 2.0)");
    assert!(
        matches!(error, LowerError::Mismatch { builtin: "dot", .. }),
        "{error}"
    );
    assert_eq!(at.as_deref(), Some("dot"));
    // Application carries no hint in the kernel, so a head with none has no place.
    let (error, _) = lower("1.0 2.0");
    assert!(matches!(error, LowerError::NotAFunction { .. }), "{error}");
    let (error, at) = lower("bass p.0");
    assert!(
        matches!(error, LowerError::TimeOfPosition { .. }),
        "{error}"
    );
    assert_eq!(at.as_deref(), Some("bass"));
    let (error, _) = lower("p");
    assert!(
        matches!(error, LowerError::NotADistance { width: 3, .. }),
        "{error}"
    );
}

#[test]
fn frame_stage_runs_without_a_position() {
    let residual = scene("length p - (t + treble t)");
    let tables = Tables {
        step_seconds: 1.0,
        values: vec![],
    };
    let values = residual.frame(1.0, &features, &tables);
    let add = residual
        .program
        .nodes
        .iter()
        .position(|n| describe(n) == "add")
        .unwrap();
    assert_eq!(values[add], [11.0]);
    let length = residual
        .program
        .nodes
        .iter()
        .position(|n| describe(n) == "length")
        .unwrap();
    assert!(values[length].is_empty());
}

/// A node's op in a word: a builtin's name, a given as printed, a constant's value.
fn describe(node: &nagelfluh::residual::Node) -> String {
    match &node.op {
        Op::Builtin(b) => b.name.to_string(),
        Op::Given(Role::Position(axis)) => format!("p.{}", ["x", "y", "z"][*axis]),
        Op::Given(Role::Time) => "t".into(),
        Op::Sample(name) => name.to_string(),
        Op::Constant(x) => x.to_string(),
        other => format!("{other:?}"),
    }
}
