//! A host's module, from outside the crate: its constants, base types and clashes.

use std::sync::Arc;

use nagelfluh::{
    environment::{Environment, ModuleError},
    kernel::{Checker, Term},
    parse::parse_in,
    scene::lower,
    wgsl::emit,
};
use nagelfluh_module::{
    ColourRole, Constant, Control, Declaration, Kind, LoadError, Module, Parameter, Realisations,
    Type, TypeFormer, Value, Wgsl,
};

fn twice() -> Declaration {
    let compute: nagelfluh_module::Compute =
        Arc::new(|a| Ok(Value::scalar(2.0 * a[0].numbers().unwrap_or(&[0.0])[0])));
    let constant = Constant {
        parameters: vec![Parameter {
            name: "x".into(),
            ty: Type::num(1),
            control: Control::default(),
        }],
        result: Type::num(1),
        typing: None,
        componentwise: false,
        realisations: Realisations {
            fold: Some(compute.clone()),
            frame: Some(compute),
            pixel: Some(Wgsl {
                expression: "twice({0})".into(),
                helper: Some("fn twice(x: f32) -> f32 { return 2.0 * x; }".into()),
            }),
            ..Realisations::default()
        },
    };
    Declaration {
        name: "twice".into(),
        kind: Kind::Constant(constant),
        tooltip: None,
        colour: ColourRole::Number,
    }
}

fn host() -> Module {
    let wave = Declaration {
        name: "Wave".into(),
        kind: Kind::TypeFormer(TypeFormer { widths: 0 }),
        tooltip: None,
        colour: ColourRole::Track,
    };
    Module {
        name: "host".into(),
        requires: vec![],
        declarations: vec![twice(), wave],
    }
}

fn environment() -> Environment {
    Environment::with_modules(vec![host()], &[]).unwrap()
}

fn reduced(src: &str) -> String {
    parse_in(src, &environment())
        .unwrap()
        .unwrap()
        .reduce()
        .to_string()
}

#[test]
fn a_host_constant_folds_stays_stuck_and_emits_its_helper_once() {
    assert_eq!(reduced("twice 2.0"), "4.0");
    assert_eq!(reduced("twice t"), "twice(t)");
    let term = parse_in("twice p.0 + twice p.1", &environment())
        .unwrap()
        .unwrap();
    let text = emit(&lower(&term).unwrap(), "f", "S").unwrap().text;
    assert_eq!(text.matches("fn twice").count(), 1, "{text}");
    assert!(text.contains("twice(p.x)"), "{text}");
}

#[test]
fn a_host_constant_is_typed_by_its_declared_types() {
    let term = parse_in("twice (1.0, 2.0)", &environment())
        .unwrap()
        .unwrap();
    let error = Checker::new().infer(&term).unwrap_err();
    assert_eq!(error.message, "x: expected Num 1, found Num 2");
}

#[test]
fn a_host_base_type_is_a_type() {
    let term: Term = parse_in("(w : Wave) => 1.0", &environment())
        .unwrap()
        .unwrap();
    let ty = Checker::new().infer(&term).unwrap();
    assert_eq!(Checker::new().show(&ty), "(Wave -> Num 1)");
}

#[test]
fn a_name_declared_twice_is_a_load_error() {
    let clash = Module {
        name: "clash".into(),
        requires: vec![],
        declarations: vec![twice()],
    };
    let error = Environment::with_modules(vec![host(), clash], &[]).unwrap_err();
    assert_eq!(
        error,
        ModuleError::Load(LoadError::Twice {
            name: "twice".into(),
            first: "host".into(),
            second: "clash".into()
        })
    );
}

#[test]
fn a_host_module_may_not_redeclare_a_standard_name() {
    let mut add = twice();
    add.name = "add".into();
    let module = Module {
        name: "mine".into(),
        requires: vec![],
        declarations: vec![add],
    };
    assert!(matches!(
        Environment::with_modules(vec![module], &[]),
        Err(ModuleError::Load(LoadError::Twice { .. }))
    ));
}

#[test]
fn a_host_given_is_read_per_frame_by_name() {
    use nagelfluh::{eval::Tables, scene::lower_in};
    use nagelfluh_module::{Given, GivenStage};
    let speed = Declaration {
        name: "speed".into(),
        kind: Kind::Given(Given {
            ty: Type::num(1),
            stage: GivenStage::Frame,
        }),
        tooltip: None,
        colour: ColourRole::Number,
    };
    let module = Module {
        name: "car".into(),
        requires: vec![],
        declarations: vec![speed],
    };
    let environment = Environment::with_modules(vec![module], &[]).unwrap();
    let term = parse_in("length p - speed * 2.0", &environment)
        .unwrap()
        .unwrap();
    let residual = lower_in(&term, &environment).unwrap();
    let tables = Tables {
        step_seconds: 1.0,
        values: vec![],
        handles: vec![],
    };
    let givens = |name: &str, _: usize| if name == "speed" { 3.0 } else { 0.0 };
    let frame = residual.frame_with(&givens, &|_, _| 0.0, &tables);
    assert!(frame.iter().any(|v| v.as_slice() == [6.0]), "{frame:?}");
}

#[test]
fn a_tuple_of_a_variable_width_adds_widths_with_the_declared_add() {
    use nagelfluh::scene::{Track, compile};
    let src = "f : (n : Nat) -> Num n -> Num (n + 1) = n => x => (x, 1.0); length (f 3 p) - 1.0";
    let track = Track {
        features: vec![],
        duration_seconds: 1.0,
    };
    compile(src, &track).unwrap_or_else(|e| panic!("{}", e.render(src)));
}

#[test]
fn a_module_definition_is_checked_against_what_precedes_it() {
    let definition = |name: &str, source: &str| Declaration {
        name: name.into(),
        kind: Kind::Definition {
            source: source.into(),
        },
        tooltip: None,
        colour: ColourRole::Number,
    };
    let module = Module {
        name: "lib".into(),
        requires: vec!["host".into()],
        declarations: vec![
            definition("four", "twice 2.0"),
            definition("eight", "twice four"),
        ],
    };
    let environment = Environment::with_modules(vec![host(), module], &[]).unwrap();
    assert_eq!(
        parse_in("eight", &environment)
            .unwrap()
            .unwrap()
            .reduce()
            .to_string(),
        "8.0"
    );
    let broken = Module {
        name: "broken".into(),
        requires: vec![],
        declarations: vec![definition("bad", "length 1.0")],
    };
    let error = Environment::with_modules(vec![broken], &[]).unwrap_err();
    assert!(
        matches!(error, ModuleError::Definition { ref name, .. } if name == "bad"),
        "{error}"
    );
}

/// A whole-track value of the host: samples per second.
#[derive(Debug)]
struct Samples(Vec<f32>);

/// A module with a base type `Wave`, a given `wave`, a track constant `louder` and a frame
/// reader `level`; `computed` counts the runs of `louder`.
fn waves(computed: Arc<std::sync::atomic::AtomicUsize>) -> Module {
    use nagelfluh_module::{Given, GivenStage, Handle, TrackComputation};
    let wave = || Type::named("Wave");
    let declaration = |name: &str, kind| Declaration {
        name: name.into(),
        kind,
        tooltip: None,
        colour: ColourRole::Track,
    };
    let parameter = |name: &str, ty| Parameter {
        name: name.into(),
        ty,
        control: Control::default(),
    };
    let louder = Constant {
        parameters: vec![parameter("gain", Type::num(1)), parameter("wave", wave())],
        result: wave(),
        typing: None,
        componentwise: false,
        realisations: Realisations {
            track: Some(TrackComputation {
                compute: Arc::new(move |a| {
                    computed.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let gain = a[0].numbers().unwrap()[0];
                    let Value::Handle(handle) = &a[1] else {
                        unreachable!()
                    };
                    let samples = handle.payload::<Samples>("waves")?;
                    let louder = samples.0.iter().map(|x| x * gain).collect();
                    Ok(Value::Handle(Handle::new("Wave", "waves", Samples(louder))))
                }),
            }),
            ..Realisations::default()
        },
    };
    let level = Constant {
        parameters: vec![parameter("wave", wave()), parameter("time", Type::num(1))],
        result: Type::num(1),
        typing: None,
        componentwise: false,
        realisations: Realisations {
            frame: Some(Arc::new(|a| {
                let Value::Handle(handle) = &a[0] else {
                    unreachable!()
                };
                let samples = handle.payload::<Samples>("waves")?;
                let second = a[1].numbers().unwrap()[0] as usize;
                Ok(Value::scalar(samples.0.get(second).copied().unwrap_or(0.0)))
            })),
            ..Realisations::default()
        },
    };
    Module {
        name: "waves".into(),
        requires: vec![],
        declarations: vec![
            declaration("Wave", Kind::TypeFormer(TypeFormer { widths: 0 })),
            declaration(
                "wave",
                Kind::Given(Given {
                    ty: wave(),
                    stage: GivenStage::Track,
                }),
            ),
            declaration("louder", Kind::Constant(louder)),
            declaration("level", Kind::Constant(level)),
        ],
    }
}

#[test]
fn a_whole_track_value_is_computed_once_per_edit_and_read_per_frame() {
    use nagelfluh::{
        eval::TrackMemo,
        scene::{Track, lower_in},
    };
    use nagelfluh_module::Handle;
    use std::sync::atomic::{AtomicUsize, Ordering};
    let computed = Arc::new(AtomicUsize::new(0));
    let environment = Environment::with_modules(vec![waves(computed.clone())], &[]).unwrap();
    let wave = Value::Handle(Handle::new("Wave", "host", Samples(vec![0.1, 0.2, 0.3])));
    let givens = |name: &str| (name == "wave").then(|| wave.clone());
    let track = Track {
        features: vec![],
        duration_seconds: 3.0,
    };
    let mut memo = TrackMemo::default();
    let run = |src: &str, memo: &mut TrackMemo| {
        let term = parse_in(src, &environment).unwrap().unwrap();
        let residual = lower_in(&term, &environment).unwrap();
        let tables = residual
            .tabulate_with(&track, &|_, _| 0.0, &givens, memo)
            .unwrap();
        residual.distance([0.0; 3], 2.0, &|_, _| 0.0, &tables)
    };
    assert!((run("0.0 - level (louder 2.0 wave) t", &mut memo) + 0.6).abs() < 1e-6);
    assert_eq!(computed.load(Ordering::Relaxed), 1);
    run("length p - level (louder 2.0 wave) t", &mut memo);
    assert_eq!(
        computed.load(Ordering::Relaxed),
        1,
        "the same application is taken from the memo"
    );
    run("0.0 - level (louder 3.0 wave) t", &mut memo);
    assert_eq!(computed.load(Ordering::Relaxed), 2);
}

#[test]
fn a_whole_track_value_cannot_be_read_per_pixel() {
    let environment = Environment::with_modules(vec![waves(Arc::default())], &[]).unwrap();
    let term = parse_in("level wave p.0", &environment).unwrap().unwrap();
    assert!(lower(&term).is_err());
}

#[test]
fn viz_data_offers_its_types_and_reads_a_curve_per_frame() {
    use nagelfluh::scene::{Track, lower_in};
    use nagelfluh_module::{Given, GivenStage};
    let given = Declaration {
        name: "level".into(),
        kind: Kind::Given(Given {
            ty: Type::named("Curve"),
            stage: GivenStage::Track,
        }),
        tooltip: None,
        colour: ColourRole::Track,
    };
    let host = Module {
        name: "host".into(),
        requires: vec![viz_data::module::NAME.into()],
        declarations: vec![given],
    };
    let environment =
        Environment::with_modules(vec![viz_data::module::module(), host], &[]).unwrap();
    let curve = viz_data::Curve::linear(2, 1.0, vec![1.0, 10.0, 2.0, 20.0, 3.0, 30.0]).unwrap();
    let level =
        viz_data::module::handle(std::sync::Arc::new(viz_data::Value::Curve(curve)), "host");
    let givens = |name: &str| (name == "level").then(|| level.clone());
    let src = "first = read level; length p - first t - column 1 level t";
    let residual = lower_in(&parse_in(src, &environment).unwrap().unwrap(), &environment).unwrap();
    let track = Track {
        features: vec![],
        duration_seconds: 3.0,
    };
    let tables = residual
        .tabulate_with(&track, &|_, _| 0.0, &givens, &mut Default::default())
        .unwrap();
    let distance = residual.distance([0.0; 3], 1.5, &|_, _| 0.0, &tables);
    assert!((distance - (0.0 - 2.5 - 25.0)).abs() < 1e-5, "{distance}");
}

#[test]
fn an_argument_of_the_wrong_type_is_reported_at_the_argument_with_the_parameter_name() {
    let environment = Environment::with_modules(vec![waves(Arc::default())], &[]).unwrap();
    let src = "louder wave wave";
    let term = parse_in(src, &environment).unwrap().unwrap();
    let error = Checker::new().infer(&term).unwrap_err();
    assert_eq!(error.message, "gain: expected Num 1, found Wave");
    assert_eq!(&src[error.span.unwrap()], "wave");
}

#[test]
fn a_node_is_coloured_by_its_type_declaration_role() {
    use nagelfluh::editor::{Live, NodeKind};
    let kind_with = |colour: ColourRole| {
        let mut module = waves(Arc::default());
        module.declarations[0].colour = colour;
        let environment = Environment::with_modules(vec![module], &[]).unwrap();
        let graph = nagelfluh::scene::editor_graph(
            "w = louder 2.0 wave; length p - level w t",
            &environment,
        )
        .unwrap();
        (graph.nodes[0].kind, graph.nodes[0].live)
    };
    assert_eq!(
        kind_with(ColourRole::Signal),
        (NodeKind::Signal, Live::Curve)
    );
    assert_eq!(
        kind_with(ColourRole::Track),
        (NodeKind::Track, Live::Nothing)
    );
}

/// A module with one constant, `counted`, that doubles its argument when folded and counts
/// its calls.
fn counting(calls: Arc<std::sync::atomic::AtomicUsize>) -> Module {
    let compute: nagelfluh_module::Compute = Arc::new(move |a| {
        calls.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Ok(Value::scalar(2.0 * a[0].numbers().unwrap_or(&[0.0])[0]))
    });
    let constant = Constant {
        parameters: vec![Parameter {
            name: "x".into(),
            ty: Type::num(1),
            control: Control::default(),
        }],
        result: Type::num(1),
        typing: None,
        componentwise: false,
        realisations: Realisations {
            fold: Some(compute.clone()),
            frame: Some(compute),
            ..Realisations::default()
        },
    };
    Module {
        name: "counting".into(),
        requires: vec![],
        declarations: vec![Declaration {
            name: "counted".into(),
            kind: Kind::Constant(constant),
            tooltip: None,
            colour: ColourRole::Number,
        }],
    }
}

#[test]
fn a_shared_value_is_evaluated_once() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let calls = Arc::new(AtomicUsize::new(0));
    let environment = Environment::with_modules(vec![counting(calls.clone())], &[]).unwrap();
    let source = "a = counted 1.5; b = a + a; f = (x : Num 1) => x * a + b; length p - f a - f b";
    let term = parse_in(source, &environment).unwrap().unwrap();
    nagelfluh::scene::lower_in(&term, &environment).unwrap();
    assert_eq!(calls.load(Ordering::Relaxed), 1);
}

#[test]
fn a_value_shared_at_two_depths_prints_with_its_variable_at_each() {
    // `s` reads `y`: index 0 beside the inner λ, index 1 inside it.
    let source = "(y : Num 1) => (s = y * y; (s, (x : Num 1) => x + s))";
    let term = parse_in(source, &environment()).unwrap().unwrap();
    let printed = nagelfluh::kernel::normalize(&term).to_string();
    assert_eq!(printed, "λ. (mul(0, 0), λ. add(0, mul(1, 1)))");
}
