//! A host's module, from outside the crate: its constants, base types and clashes.

use std::sync::Arc;

use nagelfluh::{
    environment::Environment,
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
    assert_eq!(error.message, "twice takes other arguments");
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
        LoadError::Twice {
            name: "twice".into(),
            first: "host".into(),
            second: "clash".into()
        }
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
        Err(LoadError::Twice { .. })
    ));
}
