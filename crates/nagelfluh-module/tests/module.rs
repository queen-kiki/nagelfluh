//! Modules from outside: one dummy for each kind of declaration, and the errors of loading.

use std::sync::Arc;

use nagelfluh_module::{
    ColourRole, Constant, Control, Declaration, Given, GivenStage, Handle, HandleError, Kind,
    LoadError, Module, Parameter, Realisations, TrackComputation, Type, TypeFormer, Value, Wgsl,
    load,
};

/// The payload of a dummy base type.
#[derive(Debug)]
struct Samples(Vec<f32>);

fn declaration(name: &str, kind: Kind) -> Declaration {
    Declaration {
        name: name.into(),
        kind,
        tooltip: None,
        colour: ColourRole::Number,
    }
}

/// A module with a type former, a constant over it with every realisation, a given and a
/// definition.
fn dummy() -> Module {
    let loudest = Constant {
        parameters: vec![Parameter {
            name: "sound".into(),
            ty: Type::named("Wave"),
            control: Control::default(),
        }],
        result: Type::num(1),
        typing: None,
        componentwise: false,
        realisations: Realisations {
            track: Some(TrackComputation {
                compute: Arc::new(|arguments| {
                    let Value::Handle(handle) = &arguments[0] else {
                        unreachable!()
                    };
                    let samples = handle.payload::<Samples>("dummy")?;
                    Ok(Value::scalar(samples.0.iter().copied().fold(0.0, f32::max)))
                }),
            }),
            ..Realisations::default()
        },
    };
    let twice = Constant {
        parameters: vec![Parameter {
            name: "x".into(),
            ty: Type::num(1),
            control: Control {
                minimum: Some(0.0),
                maximum: Some(1.0),
                ..Control::default()
            },
        }],
        result: Type::num(1),
        typing: None,
        componentwise: true,
        realisations: Realisations {
            fold: Some(Arc::new(|a| {
                Ok(Value::scalar(2.0 * a[0].numbers().unwrap()[0]))
            })),
            frame: Some(Arc::new(|a| {
                Ok(Value::scalar(2.0 * a[0].numbers().unwrap()[0]))
            })),
            pixel: Some(Wgsl {
                expression: "(2.0 * {0})".into(),
                helper: None,
            }),
            ..Realisations::default()
        },
    };
    Module {
        name: "dummy".into(),
        requires: vec![],
        declarations: vec![
            declaration("Wave", Kind::TypeFormer(TypeFormer { widths: 0 })),
            declaration("loudest", Kind::Constant(loudest)),
            declaration("twice", Kind::Constant(twice)),
            declaration(
                "wave",
                Kind::Given(Given {
                    ty: Type::named("Wave"),
                    stage: GivenStage::Track,
                }),
            ),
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
fn a_module_of_every_kind_of_declaration_loads() {
    let loaded = load(vec![dummy()]).unwrap();
    assert_eq!(loaded.modules[0].declarations.len(), 5);
}

#[test]
fn a_track_computation_reads_its_handle() {
    let module = dummy();
    let Kind::Constant(loudest) = &module.declarations[1].kind else {
        unreachable!()
    };
    let wave = Value::Handle(Handle::new("Wave", "host", Samples(vec![0.1, 0.7, 0.3])));
    let compute = &loudest.realisations.track.as_ref().unwrap().compute;
    assert_eq!(compute(&[wave]).unwrap(), Value::scalar(0.7));
}

#[test]
fn a_wrong_payload_is_an_error_naming_both_modules() {
    let wrong = Handle::new("Wave", "host", 42_u32);
    let error = wrong.payload::<Samples>("dummy").unwrap_err();
    let HandleError::WrongPayload {
        made_by, wanted_by, ..
    } = &error;
    assert_eq!((made_by.as_str(), wanted_by.as_str()), ("host", "dummy"));
}

#[test]
fn modules_load_after_those_they_require() {
    let user = Module {
        name: "user".into(),
        requires: vec!["dummy".into()],
        declarations: vec![declaration(
            "level",
            Kind::Given(Given {
                ty: Type::named("Wave"),
                stage: GivenStage::Track,
            }),
        )],
    };
    let loaded = load(vec![user, dummy()]).unwrap();
    let names: Vec<&str> = loaded.modules.iter().map(|m| m.name.as_str()).collect();
    assert_eq!(names, ["dummy", "user"]);
}

#[test]
fn loading_reports_a_missing_requirement_a_name_twice_and_an_unknown_type() {
    let needs = |required: &str| Module {
        name: "needs".into(),
        requires: vec![required.into()],
        declarations: vec![],
    };
    assert_eq!(
        load(vec![needs("absent")]).err(),
        Some(LoadError::Missing {
            module: "needs".into(),
            required: "absent".into()
        })
    );
    let mut copy = dummy();
    copy.name = "copy".into();
    assert!(matches!(
        load(vec![dummy(), copy]),
        Err(LoadError::Twice { .. })
    ));
    let stranger = Module {
        name: "stranger".into(),
        requires: vec![],
        declarations: vec![declaration(
            "level",
            Kind::Given(Given {
                ty: Type::named("Wave"),
                stage: GivenStage::Track,
            }),
        )],
    };
    assert!(matches!(
        load(vec![dummy(), stranger]),
        Err(LoadError::UnknownType { .. })
    ));
}
