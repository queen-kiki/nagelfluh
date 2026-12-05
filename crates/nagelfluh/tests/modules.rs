//! Modules: files using files through a host, by label; files with givens as functions; givens
//! by label; unknown modules, cycles, evaluation once and the cache by content; native modules'
//! types, constants, host-supplied constants and definitions; the hint naming the module that
//! provides an unbound name; a program split into a module and its user has the value of the
//! program in one file.

use std::sync::Arc;

use nagelfluh::{
    host::{Host, ModuleError},
    kernel::{FindingKind, Severity},
    modules::{scene, track},
    parse::{Supply, SyntaxError, core_environment, evaluate_parsed, parse_file, print},
    residual::Op,
    scene::{compile, sources_of},
};
use nagelfluh_module::{
    Constant, Control, Declaration, Kind, Module, Parameter, Realisations, Type, Value,
};
use proptest::prelude::*;

/// The value of `source` run with no inputs, printed, and the kinds of its error findings.
fn run(host: &Host, source: &str) -> Result<(String, Vec<FindingKind>), Vec<SyntaxError>> {
    let parsed = parse_file(source, &core_environment(), host)?;
    let ran = evaluate_parsed(&parsed, Supply::Values(&[])).unwrap();
    let errors = ran
        .findings
        .iter()
        .filter(|f| f.severity() == Severity::Error)
        .map(|f| f.kind.clone())
        .collect();
    Ok((ran.value.map_or("stopped".into(), |v| print(&v)), errors))
}

fn value(host: &Host, source: &str) -> String {
    let (value, errors) = run(host, source).unwrap();
    assert!(errors.is_empty(), "{errors:?}");
    value
}

fn syntax_errors(host: &Host, source: &str) -> Vec<SyntaxError> {
    run(host, source).unwrap_err()
}

#[test]
fn a_file_uses_a_file_and_reads_its_members_by_label() {
    let host = Host::new().with_source("shapes", "provide (a: 1.0, b: 2.0)");
    assert_eq!(value(&host, "use shapes;\nprovide shapes.b"), "2");
    assert_eq!(
        value(&host, "use shapes;\nprovide shapes.a + shapes.b"),
        "3"
    );
}

#[test]
fn a_module_lists_its_members_in_order() {
    let host = Host::new().with_source("shapes", "hidden = 3.0;\nprovide (a: hidden, b: 2.0)");
    assert_eq!(host.members("shapes").unwrap(), vec!["a", "b"]);
    assert!(host.members("nowhere").is_err());
}

#[test]
fn a_private_definition_is_not_a_member() {
    let host = Host::new().with_source("m", "hidden = 3.0;\nprovide (a: hidden)");
    assert_eq!(value(&host, "use m;\nprovide m.a"), "3");
    let (_, errors) = run(&host, "use m;\nprovide m.hidden").unwrap();
    assert!(
        errors
            .iter()
            .any(|e| matches!(e, FindingKind::LabelMissing)),
        "{errors:?}"
    );
}

#[test]
fn a_module_provides_a_type() {
    let colour = "grey = (v :: Num) => (v, v, v);\nprovide (Rgb: (Num, Num, Num), grey: grey)";
    let host = Host::new().with_source("colour", colour);
    let user = "use colour;\nc = colour.grey 0.5 :: colour.Rgb;\nprovide c";
    assert_eq!(value(&host, user), "0.5, 0.5, 0.5");
    let (_, errors) = run(&host, "use colour;\nprovide \"a\" :: colour.Rgb").unwrap();
    assert!(!errors.is_empty());
}

#[test]
fn a_file_with_givens_is_a_function_of_the_record_of_them() {
    let bulb = "p = given (power: Num);\nq = given (size: Num);\nprovide p.power * q.size";
    let host = Host::new().with_source("bulb", bulb);
    let user = "use bulb;\nprovide bulb (power: 8.0, size: 0.5)";
    assert_eq!(value(&host, user), "4");
    for wrong in [
        "use bulb;\nprovide bulb (pow: 8.0, size: 0.5)",
        "use bulb;\nprovide bulb (power: 8.0)",
    ] {
        let (_, errors) = run(&host, wrong).unwrap();
        assert!(
            errors.iter().any(|e| matches!(e, FindingKind::NothingFits)),
            "{wrong}: {errors:?}"
        );
    }
}

#[test]
fn givens_with_one_label_are_one_input() {
    let source = "a = given (x: Num);\nb = given (x: Num, y: Num);\nprovide a.x + b.x + b.y";
    let parsed = parse_file(source, &core_environment(), &Host::new()).unwrap();
    let labels: Vec<_> = parsed.givens.iter().map(|g| g.label.clone()).collect();
    assert_eq!(labels, [Some("x".into()), Some("y".into())]);
}

#[test]
fn a_label_given_again_with_another_type_is_an_error_at_the_second() {
    let source = "a = given (x: Num);\nb = given (x: Text);\nprovide a.x";
    let errors = syntax_errors(&Host::new(), source);
    let [SyntaxError::GivenConflict { label, span, first }] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(label, "x");
    assert_eq!(&source[span.clone()], "given (x: Text)");
    assert_eq!(&source[first.clone()], "given (x: Num)");
}

#[test]
fn a_given_whose_type_uses_a_failed_use_reports_the_use_only() {
    let source = "use nope;\nin = given (x: nope.T);\nprovide in.x";
    let errors = syntax_errors(&Host::new().with_source("sdf", "provide (a: 1.0)"), source);
    assert!(
        matches!(errors.as_slice(), [SyntaxError::UnknownModule { .. }]),
        "{errors:?}"
    );
}

/// `data` and `audio` map every declaration: types, constants, the given `audio` and the 336
/// definitions of the prelude, which are members of the record `audio` gives for its given.
#[test]
fn data_and_audio_map_every_declaration() {
    let host = Host::new()
        .with_native(viz_data::module::module())
        .with_native(viz_audio::module::module());
    for module in ["data", "audio"] {
        let unmapped = host.unmapped(module);
        assert!(unmapped.is_empty(), "{module}: {unmapped:?}");
    }
}

/// A native module with givens is a function from their record; what it offers, constants and
/// definitions, is read from the record it gives.
#[test]
fn a_native_module_with_givens_is_a_function_of_them() {
    let host = Host::new()
        .with_native(viz_data::module::module())
        .with_native(viz_audio::module::module())
        .with_std();
    let members = host.members("audio").unwrap();
    for offered in ["rms", "mel_2", "stft"] {
        assert!(members.iter().any(|m| m == offered), "{offered}");
    }
    let source = "use math;\nuse audio;\nuse data;\n\
        in = given (p: (Num, Num, Num), t: Num, sound: data.Sound);\n\
        a = audio (audio: in.sound);\n\
        provide math.length in.p - a.rms in.t - data.read (a.rms_curve 2048.0 512.0 in.sound) in.t";
    let parsed = parse_file(source, &core_environment(), &host).unwrap();
    let checked = evaluate_parsed(&parsed, Supply::Types).unwrap();
    let errors: Vec<_> = checked
        .findings
        .iter()
        .filter(|f| f.severity() == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_module_the_host_does_not_know_is_an_error_at_its_name() {
    let host = Host::new().with_source("sdf", "provide (a: 1.0)");
    let source = "use nope;\nprovide 1.0";
    let errors = syntax_errors(&host, source);
    let [SyntaxError::UnknownModule { name, span, known }] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!((name.as_str(), &source[span.clone()]), ("nope", "nope"));
    assert_eq!(known, &["sdf".to_owned()]);
}

#[test]
fn a_name_may_not_shadow_a_used_module() {
    let host = Host::new().with_source("m", "provide (a: 1.0)");
    let errors = syntax_errors(&host, "use m;\nm = 2.0;\nprovide m");
    assert!(matches!(
        errors.as_slice(),
        [SyntaxError::DefinedTwice { .. }]
    ));
}

#[test]
fn a_cycle_of_use_is_an_error_naming_the_cycle() {
    let host = Host::new()
        .with_source("a", "use b;\nprovide (x: b.x)")
        .with_source("b", "use a;\nprovide (x: a.x)");
    let errors = syntax_errors(&host, "use a;\nprovide a.x");
    let [SyntaxError::Module { error, .. }] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(
        **error,
        ModuleError::Cycle {
            cycle: vec!["a".into(), "b".into(), "a".into()]
        }
    );
}

#[test]
fn a_module_used_twice_is_evaluated_once() {
    let host = Host::new()
        .with_source("m", "provide (x: 1.0)")
        .with_source("a", "use m;\nprovide (x: m.x)")
        .with_source("b", "use m;\nprovide (y: m.x)");
    assert_eq!(value(&host, "use a;\nuse b;\nprovide a.x + b.y"), "2");
    assert_eq!(host.loads(), 3);
}

#[test]
fn an_unchanged_module_is_not_loaded_again_and_a_changed_one_is() {
    let mut host = Host::new()
        .with_source("m", "provide (x: 1.0)")
        .with_source("a", "use m;\nprovide (x: m.x)");
    let user = "use a;\nprovide a.x";
    assert_eq!(value(&host, user), "1");
    let loads = host.loads();
    assert_eq!(value(&host, user), "1");
    assert_eq!(host.loads(), loads);
    host.set_source("m", "provide (x: 2.0)");
    assert_eq!(value(&host, user), "2");
    assert_eq!(host.loads(), loads + 2, "m and a, which uses it");
}

/// A native module with a base type, a constant, a host-supplied constant and a definition.
fn dummy() -> Module {
    let parameter = || Parameter {
        name: "x".into(),
        ty: Type::num(1),
        control: Control::default(),
    };
    let twice = Constant {
        parameters: vec![parameter()],
        result: Type::num(1),
        widths: None,
        componentwise: true,
        realisations: Realisations {
            frame: Some(Arc::new(|a| {
                Ok(Value::scalar(2.0 * a[0].numbers().unwrap()[0]))
            })),
            ..Realisations::default()
        },
    };
    let level = Constant {
        parameters: vec![parameter()],
        result: Type::num(1),
        widths: None,
        componentwise: false,
        realisations: Realisations {
            supplied: true,
            ..Realisations::default()
        },
    };
    let declaration = |name: &str, kind| Declaration {
        name: name.into(),
        kind,
        tooltip: None,
    };
    Module {
        name: "dummy".into(),
        requires: vec![],
        declarations: vec![
            declaration("Wave", Kind::Type),
            declaration("twice", Kind::Constant(twice.clone())),
            declaration("twice_of", Kind::Uncurried(twice)),
            declaration("level", Kind::Constant(level)),
            declaration(
                "four",
                Kind::Definition {
                    source: "twice 2.0".into(),
                },
            ),
        ],
    }
}

#[test]
fn a_native_module_offers_types_constants_and_definitions() {
    let host = Host::new().with_native(dummy());
    assert_eq!(value(&host, "use dummy;\nprovide dummy.twice 1.5"), "3");
    assert_eq!(value(&host, "use dummy;\nprovide dummy.four"), "4");
    assert_eq!(value(&host, "use dummy;\nprovide dummy.Wave"), "Wave");
    let input = "use dummy;\nw = given (wave: dummy.Wave);\nprovide w.wave";
    let parsed = parse_file(input, &core_environment(), &host).unwrap();
    let ran = evaluate_parsed(&parsed, Supply::Types).unwrap();
    assert_eq!(print(&ran.value.unwrap()), "Wave");
    assert!(host.unmapped("dummy").is_empty());
}

#[test]
fn an_uncurried_constant_takes_the_record_of_its_parameters() {
    let host = Host::new().with_native(dummy());
    let labelled = "use dummy;\nprovide dummy.twice_of (x: 1.5)";
    assert_eq!(value(&host, labelled), "3");
    // A record that holds the label dissolves into the argument.
    let dissolved = "use dummy;\nsettings = (inner: (x: 2.0));\n\
        provide dummy.twice_of (settings.inner)";
    assert_eq!(value(&host, dissolved), "4");
}

#[test]
fn a_file_over_a_native_module_is_the_module_and_reads_its_native_side() {
    let file = "native use dummy;\nsix = dummy.twice 3.0;\n\
        canvas_style = (Wave: (colour: #green));\n\
        provide (Wave: dummy.Wave, twice: dummy.twice, six: six, canvas_style: canvas_style)";
    let host = Host::new().with_native(dummy()).with_source("dummy", file);
    assert_eq!(value(&host, "use dummy;\nprovide dummy.six"), "6");
    assert_eq!(value(&host, "use dummy;\nprovide dummy.twice 1.5"), "3");
    assert_eq!(value(&host, "use dummy;\nprovide dummy.Wave"), "Wave");
    // Any file reads the native side so; a name without one is an unknown module.
    let beside = "native use dummy;\nprovide dummy.twice 1.0";
    assert_eq!(value(&host, beside), "2");
    let none = parse_file("native use std;\nprovide 1.0", &core_environment(), &host);
    assert!(none.is_err());
    let styles = host.canvas_styles(&["dummy".to_owned()]);
    assert_eq!(styles.len(), 1);
    assert_eq!(print(&styles[0].0), "Wave");
}

#[test]
fn a_host_supplied_constant_never_computes() {
    let host = Host::new().with_native(dummy());
    let printed = value(&host, "use dummy;\nprovide dummy.level 1.0");
    assert_ne!(printed, "1.0");
    let host = Host::new().with_native(track::module(&["rms"]));
    let source = "use track;\nin = given (p: (Num, Num, Num), t: Num);\nprovide track.rms in.t";
    let compiled = compile(source, &sources_of(&scene::module()), &host).unwrap();
    let nodes = &compiled.residual.program.nodes;
    assert!(nodes.iter().any(|n| matches!(n.op, Op::Feature(_))));
}

#[test]
fn an_unbound_name_a_module_provides_names_that_module() {
    let host = Host::new()
        .with_native(track::module(&["rms"]))
        .with_source("other", "provide (x: 1.0)");
    let errors = syntax_errors(&host, "provide rms 0.0");
    let [SyntaxError::Unbound { provided_by, .. }] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(provided_by.as_deref(), Some("track"));
    assert!(
        errors[0]
            .to_string()
            .contains("the module track provides it")
    );
    let errors = syntax_errors(&host, "provide x");
    let [SyntaxError::Unbound { provided_by, .. }] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(provided_by, &None, "a file not loaded yet is not read");
    assert_eq!(value(&host, "use other;\nprovide other.x"), "1");
    let errors = syntax_errors(&host, "provide x");
    let [SyntaxError::Unbound { provided_by, .. }] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(provided_by.as_deref(), Some("other"));
    let errors = syntax_errors(&host, "provide nowhere");
    assert!(matches!(
        errors.as_slice(),
        [SyntaxError::Unbound {
            provided_by: None,
            ..
        }]
    ));
}

/// A small arithmetic expression of `x`.
fn expression() -> impl Strategy<Value = String> {
    let leaf = prop_oneof![
        Just("x".to_owned()),
        (-4i32..5).prop_map(|n| format!("({n}.0)")),
    ];
    leaf.prop_recursive(4, 16, 2, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(|(a, b)| format!("({a} + {b})")),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| format!("({a} * {b})")),
            inner.clone().prop_map(|a| format!("(-{a})")),
            (inner.clone(), inner).prop_map(|(a, b)| format!("({a} - {b})")),
        ]
    })
}

proptest! {
    #[test]
    fn a_program_split_into_a_module_and_its_user_has_its_value(
        body in expression(),
        argument in -3i32..4,
    ) {
        let definition = format!("f = (x :: Num) => {body};\n");
        let whole = format!("{definition}provide f ({argument}.0)");
        let module = format!("{definition}provide (f: f)");
        let host = Host::new().with_source("m", &module);
        let split = format!("use m;\nprovide m.f ({argument}.0)");
        prop_assert_eq!(value(&host, &split), value(&Host::new(), &whole));
    }
}

/// The host serving the module files of the crate.
fn files() -> Host {
    Host::new().with_std()
}

#[test]
fn std_names_the_types_of_math() {
    let source = "use std;
p = given std.math.Vec3;
t = given Num;
ball = (q :: std.math.Vec3) => (r :: Num) => std.math.length q - r;
provide ball p 0.5";
    assert!(compile(source, &sources_of(&scene::module()), &files()).is_ok());
}

#[test]
fn a_module_inside_another_holds_types_and_numbers() {
    let source = "use std;
p = given std.math.Vec3;
t = given Num;
provide std.math.length p - std.math.sin (std.math.tau * t)";
    assert!(compile(source, &sources_of(&scene::module()), &files()).is_ok());
    let (value, errors) = run(&files(), "use std;\nprovide std.math.pi").unwrap();
    assert_eq!(value, "3.14159265358979");
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_value_that_is_no_vec2_does_not_fit_the_name() {
    let source = "use std;
p = given std.math.Vec3;
t = given Num;
provide std.math.length (p :: std.math.Vec2)";
    assert!(compile(source, &sources_of(&scene::module()), &files()).is_err());
}

#[test]
fn a_scene_using_a_module_that_uses_another_compiles_again_with_the_same_host() {
    let host = files();
    host.serve_beside(std::path::Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/scenes/mandelbulb_drawn.nf"
    )));
    let source = "use std;
p = given std.math.Vec3;
t = given Num;
provide std.math.length p";
    for round in 0..3 {
        let compiled = compile(source, &sources_of(&scene::module()), &host);
        assert!(
            compiled.is_ok(),
            "round {round}: {}",
            compiled.err().unwrap().render(source)
        );
        nagelfluh::editor::editor_graph(source, &host).unwrap();
    }
}
