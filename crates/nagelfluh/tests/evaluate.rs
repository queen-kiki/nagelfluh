//! CPU evaluation of residual programs, the stages of their nodes, and the end-to-end statement
//! that lowering preserves meaning: for random arithmetic scenes, the residual program on the
//! CPU gives what the scene gives when run on the inputs' values directly, also through a loop
//! whose count is known only per frame.

use std::sync::{Arc, LazyLock};

use nagelfluh::{
    eval::Inputs,
    host::Host,
    kernel::{Builtin, Literal, Number, Primitive, PrimitiveError, Term, builtin, number, tuple},
    modules::{scene, track},
    parse::{Environment, Supply, core_environment, evaluate_parsed, parse_file},
    residual::{LowerError, Node, Op, Residual, Stage},
    scene::{CompileError, compile, compile_in, sources_of},
};
use proptest::prelude::*;

/// Distances computed in f32 agree with the formula to this much.
const TOLERANCE: f32 = 1e-5;
/// Generated scenes per property.
const CASES: u32 = 256;

const INPUTS: &str = "use math;\nuse track;\nin = given (p: (Num, Num, Num), t: Num);\nmin = math.min;\nmax = math.max;\nabs = math.abs;\nsign = math.sign;\nsin = math.sin;\ncos = math.cos;\ntan = math.tan;\nasin = math.asin;\nacos = math.acos;\natan = math.atan;\natan2 = math.atan2;\nsqrt = math.sqrt;\npow = math.pow;\nexp = math.exp;\nlog = math.log;\nfloor = math.floor;\nfract = math.fract;\nmod = math.mod;\ncount = math.count;\nstep = math.step;\nclamp = math.clamp;\nmix = math.mix;\nsmoothstep = math.smoothstep;\nlength = math.length;\ndot = math.dot;\nnormalize = math.normalize;\nsmooth = track.smooth;\nenvelope = track.envelope;\nbass = track.bass;\ntreble = track.treble;\n";

fn try_scene(body: &str) -> Result<Residual, CompileError> {
    compile(
        &format!("{INPUTS}{body}"),
        &sources_of(&scene::module()),
        &host(),
    )
    .map(|c| c.residual)
}

fn scene(body: &str) -> Residual {
    try_scene(body).unwrap_or_else(|e| panic!("{}", e.render(&format!("{INPUTS}{body}"))))
}

fn distance(residual: &Residual, position: [f32; 3], time: f32) -> f32 {
    residual.distance(&scene::givens(position, time))
}

const SPHERE: &str = "radius = 1.5; provide length in.p - radius";

const BOX: &str = "
    b = (1.0, 0.5, 0.25);
    q = abs in.p - b;
    provide length (max q 0.0) + min (max q.0 (max q.1 q.2)) 0.0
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
    let residual = scene("wobble = sin in.t * in.t; provide length in.p - (1.0 + 2.0) - wobble");
    let program = &residual.program;
    let stage_of = |printed: &str| {
        let found = program.nodes.iter().find(|n| describe(n) == printed);
        found.unwrap_or_else(|| panic!("no node {printed}")).stage
    };
    assert_eq!(stage_of("t.0"), Stage::Frame);
    assert_eq!(stage_of("sin"), Stage::Frame);
    assert_eq!(stage_of("mul"), Stage::Frame);
    assert_eq!(stage_of("p.0"), Stage::Pixel);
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
    let want = 5.0 - 3.0 - 0.5_f32.sin() * 0.5;
    assert!((got - want).abs() < TOLERANCE);
}

#[test]
fn shared_nodes_are_one_node() {
    // `q` is used three times; each component of it is one node.
    let cube = scene(BOX);
    let subs = cube
        .program
        .nodes
        .iter()
        .filter(|n| describe(n) == "sub")
        .count();
    assert_eq!(subs, 3);
    // `a` is used twice and is one `length`.
    let shared = scene("a = length in.p; provide a * a + a");
    let lengths = shared
        .program
        .nodes
        .iter()
        .filter(|n| describe(n) == "length")
        .count();
    assert_eq!(lengths, 1);
}

#[test]
fn the_stage_of_an_input_is_its_sources() {
    let mut sources = sources_of(&scene::module());
    for source in &mut sources {
        source.stage = Stage::Frame;
    }
    let compiled = compile(&format!("{INPUTS}provide length in.p"), &sources, &host()).unwrap();
    let program = &compiled.residual.program;
    assert_eq!(program.nodes[program.result].stage, Stage::Frame);
}

#[test]
fn errors_say_what_they_found() {
    let failing = |body: &str| match try_scene(body) {
        Err(error) => error,
        Ok(_) => panic!("{body} compiled"),
    };
    assert!(matches!(
        failing("provide dot in.p (1.0, 2.0)"),
        CompileError::Check { .. }
    ));
    assert!(matches!(failing("provide 1.0 +"), CompileError::Syntax(_)));
    let error = failing("provide in.p");
    assert!(
        matches!(error, CompileError::NotOneNumber { .. }),
        "{error}"
    );
    let error = failing("provide (x :: Num) => x");
    assert!(
        matches!(error, CompileError::NotOneNumber { .. }),
        "{error}"
    );
    let error = failing("provide 1.0 | 2.0");
    assert!(
        matches!(error, CompileError::NotOneNumber { .. }),
        "{error}"
    );
    let error = failing("q = given (s: Num); provide q.s");
    assert_eq!(error.to_string(), "no source for input s");
}

#[test]
fn frame_stage_runs_without_a_position() {
    let residual = scene("provide length in.p - (in.t + 10.0)");
    let values = residual.frame(&scene::givens([0.0; 3], 1.0));
    let position = |name: &str| {
        let found = residual
            .program
            .nodes
            .iter()
            .position(|n| describe(n) == name);
        found.unwrap_or_else(|| panic!("no node {name}"))
    };
    assert_eq!(values[position("add")], [11.0]);
    assert!(values[position("length")].is_empty());
}

/// A node's op in a word: a primitive's name, an input as `label.component`, a constant's value.
fn describe(node: &Node) -> String {
    match &node.op {
        Op::Primitive(primitive) => primitive.name().to_owned(),
        Op::Input(input) => format!("{}.{}", input.label, input.component),
        Op::Constant(x) => x.to_string(),
        other => format!("{other:?}"),
    }
}

/// A primitive of the core whose results are rounded to f32: the residual program's semantics,
/// which computes each primitive in f64 on its f32 arguments and keeps the result in f32.
#[derive(Debug)]
struct InF32(Arc<dyn Primitive>);

impl Primitive for InF32 {
    fn name(&self) -> &str {
        self.0.name()
    }
    fn arity(&self) -> usize {
        self.0.arity()
    }
    fn componentwise(&self) -> bool {
        self.0.componentwise()
    }
    fn result_width(&self, widths: &[usize]) -> Option<usize> {
        self.0.result_width(widths)
    }
    fn compute(&self, arguments: &[Vec<f64>]) -> Result<Vec<f64>, PrimitiveError> {
        let exact = self.0.compute(arguments)?;
        Ok(exact.into_iter().map(|x| f64::from(x as f32)).collect())
    }
}

/// The core with each builtin computing in f32 (`InF32`), built once so its primitives are one
/// instance each.
static CORE_IN_F32: LazyLock<Environment> = LazyLock::new(|| {
    let in_f32 = |term: Term| match term.get::<Builtin>() {
        Some((b, held)) if held.is_empty() => builtin(Arc::new(InF32(b.primitive.clone()))),
        _ => term,
    };
    core_environment()
        .into_iter()
        .map(|(name, term)| (name, in_f32(term)))
        .collect()
});

/// A scene compiled with the core in f32. The kernel folds literals with those primitives, so
/// every constant of the residual program is already an f32.
fn in_f32(body: &str) -> Residual {
    let source = format!("{INPUTS}{body}");
    let compiled = compile_in(
        &source,
        &CORE_IN_F32,
        &sources_of(&scene::module()),
        &host(),
    );
    compiled
        .unwrap_or_else(|e| panic!("{}", e.render(&source)))
        .residual
}

/// Equal, or both NaN. The residual program and the direct run in f32 compute the same
/// primitives on the same f32 numbers in the same order, so they agree exactly: no tolerance.
/// This needs every literal to be an f32 number, as the generated ones (quarters) are.
fn same_number(a: f32, b: f32) -> bool {
    a == b || (a.is_nan() && b.is_nan())
}

/// The scene run directly on values of its inputs, not lowered, with the core in f32.
fn direct(body: &str, position: [f32; 3], time: f32) -> f32 {
    let parsed = parse_file(&format!("{INPUTS}{body}"), &CORE_IN_F32, &host()).unwrap();
    let numbers: Vec<_> = position.iter().map(|&x| number(f64::from(x), 0)).collect();
    let p = tuple(&numbers).unwrap();
    let t = number(f64::from(time), 0);
    let ran = evaluate_parsed(&parsed, Supply::Values(&[p, t])).unwrap();
    let value = ran.value.expect("the run finishes");
    let (literal, ()) = value.get::<Literal<Number>>().expect("a number");
    literal.value.0 as f32
}

/// A scalar expression over the inputs: arithmetic, vectors built and reduced, components of
/// componentwise results, and a function applied, which shares its argument.
fn expression() -> impl Strategy<Value = String> {
    let leaf = prop_oneof![
        (0..3usize).prop_map(|i| format!("in.p.{i}")),
        Just("in.t".to_owned()),
        (-20..20i32).prop_map(|k| format!("{:?}", f64::from(k) / 4.0)),
    ];
    leaf.prop_recursive(4, 32, 3, |inner| {
        let pair = (inner.clone(), inner.clone());
        let triple = (inner.clone(), inner.clone(), inner.clone());
        prop_oneof![
            (pair.clone(), prop_oneof![Just("+"), Just("-"), Just("*")])
                .prop_map(|((a, b), op)| format!("({a} {op} {b})")),
            (pair.clone(), prop_oneof![Just("min"), Just("max")])
                .prop_map(|((a, b), f)| format!("({f} ({a}) ({b}))")),
            (
                inner.clone(),
                prop_oneof![Just("sin"), Just("cos"), Just("abs"), Just("-")]
            )
                .prop_map(|(a, f)| format!("({f} ({a}))")),
            triple
                .clone()
                .prop_map(|(a, b, c)| format!("(length ({a}, {b}, {c}))")),
            (pair.clone(), pair.clone())
                .prop_map(|((a, b), (c, d))| format!("(dot ({a}, {b}) ({c}, {d}))")),
            (triple, 0..3usize, inner.clone())
                .prop_map(|((a, b, c), i, d)| format!("((max ({a}, {b}, {c}) ({d})).{i})")),
            inner.prop_map(|a| format!("(((x :: Num) => x * x + x) ({a}))")),
        ]
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(CASES))]

    #[test]
    fn the_residual_program_computes_what_the_scene_computes(
        body in expression(),
        position in prop::array::uniform3(-3.0f32..3.0),
        time in 0.0f32..10.0,
    ) {
        let body = format!("provide {body}");
        let lowered = distance(&in_f32(&body), position, time);
        let want = direct(&body, position, time);
        prop_assert!(same_number(lowered, want), "{body}: {lowered} want {want}");
    }
}

/// Steps the looped scenes take at most.
const MOST_STEPS: u32 = 12;

/// A loop over a record state whose count is the time, and a loop nested in its body.
/// Their literals are f32 numbers: the residual program keeps a literal in f32, the kernel in f64.
const LOOPS: [&str; 2] = [
    "f = (s :: (z: (Num, Num), d: Num)) => (z: abs s.z * 0.875 - (in.p.0, 0.25), d: s.d * 0.5 + 1.0);
     r = iterate (floor in.t) f (z: (in.p.1, in.p.2), d: 1.0);
     provide r.z.0 + r.z.1 * r.d",
    "g = (y :: Num) => iterate (floor (in.t * 0.5)) ((x :: Num) => sin x + y) y;
     provide iterate (floor in.t) g in.p.0",
];

proptest! {
    #![proptest_config(ProptestConfig::with_cases(CASES))]

    #[test]
    fn a_looped_residual_computes_what_the_scene_computes(
        which in 0..LOOPS.len(),
        steps in 0..MOST_STEPS,
        position in prop::array::uniform3(-3.0f32..3.0),
    ) {
        let body = LOOPS[which];
        let residual = in_f32(body);
        let looped = residual.program.nodes.iter().any(|n| matches!(n.op, Op::Iterate(_)));
        prop_assert!(looped);
        let time = steps as f32;
        let lowered = distance(&residual, position, time);
        let want = direct(body, position, time);
        prop_assert!(same_number(lowered, want), "{body}: {lowered} want {want}");
    }
}

#[test]
fn a_loop_count_that_is_not_whole_is_nan_at_run_time() {
    let residual = scene("provide iterate in.t ((x :: Num) => x * 2.0) in.p.0");
    assert_eq!(distance(&residual, [1.0, 0.0, 0.0], 2.0), 4.0);
    assert!(distance(&residual, [1.0, 0.0, 0.0], 1.5).is_nan());
    assert!(distance(&residual, [1.0, 0.0, 0.0], -1.0).is_nan());
}

/// A track whose `bass` is 2 t and whose `treble` is 10.
fn feature(name: &str, time: f32) -> f32 {
    if name == "bass" { 2.0 * time } else { 10.0 }
}

#[test]
fn a_feature_is_a_frame_node_the_host_fills() {
    let residual = scene("provide length in.p - bass in.t");
    let feature_node = residual
        .program
        .nodes
        .iter()
        .find(|n| matches!(n.op, Op::Feature(_)))
        .expect("a feature node");
    assert_eq!(feature_node.stage, Stage::Frame);
    let givens = scene::givens([3.0, 4.0, 0.0], 0.5);
    let inputs = Inputs {
        features: &feature,
        ..Inputs::givens(&givens)
    };
    assert_eq!(residual.distance_with(&inputs), 4.0);
}

#[test]
fn a_feature_at_a_known_time_is_still_read_from_the_host() {
    let residual = scene("provide length in.p - treble 0.5");
    let givens = scene::givens([0.0, 0.0, 12.0], 0.0);
    let inputs = Inputs {
        features: &feature,
        ..Inputs::givens(&givens)
    };
    assert_eq!(residual.distance_with(&inputs), 2.0);
}

#[test]
fn a_filtered_feature_is_a_frame_node_over_a_signal_program() {
    let residual = scene("provide length in.p - smooth 0.1 bass in.t");
    let filtered = residual
        .program
        .nodes
        .iter()
        .find(|n| matches!(n.op, Op::Filtered(0)))
        .expect("a filtered node");
    assert_eq!(filtered.stage, Stage::Frame);
    let [signal] = residual.signals.as_slice() else {
        panic!("one signal, not {}", residual.signals.len());
    };
    let program = &signal.program;
    let read = &program.nodes[program.result];
    assert!(matches!(&read.op, Op::Feature(name) if &**name == "bass"));
    assert!(matches!(program.nodes[read.children[0]].op, Op::SignalTime));
}

#[test]
fn a_feature_or_signal_read_per_pixel_is_an_error() {
    for body in ["provide bass in.p.0", "provide smooth 0.1 bass in.p.0"] {
        let error = try_scene(body).expect_err(body);
        assert!(
            matches!(error, CompileError::Lower(LowerError::TimeOfPixel { .. })),
            "{body}: {error}"
        );
    }
}

#[test]
fn a_signal_reading_an_input_is_an_error() {
    let error = try_scene("provide smooth 0.1 (s => bass in.t) in.t").err();
    assert!(
        matches!(
            error,
            Some(CompileError::Lower(LowerError::SignalReadsInput { .. }))
        ),
        "{error:?}"
    );
}

#[test]
fn an_unknown_feature_is_an_unbound_name() {
    let error = try_scene("provide loudness in.t").err();
    assert!(matches!(error, Some(CompileError::Syntax(_))), "{error:?}");
}

/// The modules scenes here may use: a track with `bass`, `treble`.
fn host() -> Host {
    Host::new()
        .with_native(track::module(&["bass", "treble"]))
        .with_std()
}
