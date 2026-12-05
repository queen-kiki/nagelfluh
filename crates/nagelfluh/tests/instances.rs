//! A constant is one instance of a primitive per host: two hosts whose modules each have a
//! constant of one name give different builtins, each computing with its own; one host gives
//! the same builtin each time.

use std::sync::Arc;

use nagelfluh::{
    host::Host,
    kernel::{Literal, Number, Term, number},
    parse::{Supply, core_environment, evaluate_parsed, parse_file},
};
use nagelfluh_module::{
    Constant, Control, Declaration, Kind, Module, Parameter, Realisations, Type, Value,
};

const PROGRAM: &str = "use m;\nx = given (a: Num);\nprovide m.f x.a";

/// A module `m` whose constant `f` multiplies its number by `factor`.
fn module(factor: f64) -> Module {
    let f = Constant {
        parameters: vec![Parameter {
            name: "x".into(),
            ty: Type::num(1),
            control: Control::default(),
        }],
        result: Type::num(1),
        widths: None,
        componentwise: true,
        realisations: Realisations {
            frame: Some(Arc::new(move |a| {
                Ok(Value::scalar(factor * a[0].numbers().unwrap()[0]))
            })),
            ..Realisations::default()
        },
    };
    Module {
        name: "m".into(),
        requires: vec![],
        declarations: vec![Declaration {
            name: "f".into(),
            kind: Kind::Constant(f),
            tooltip: None,
        }],
    }
}

/// What `source` provides, its given `a` the number 5.
fn provided(host: &Host, source: &str) -> Term {
    let parsed = parse_file(source, &core_environment(), host).unwrap();
    let ran = evaluate_parsed(&parsed, Supply::Values(&[number(5.0, 0)])).unwrap();
    ran.value.unwrap()
}

fn number_of(term: &Term) -> f64 {
    term.get::<Literal<Number>>().unwrap().0.value.0
}

#[test]
fn two_hosts_with_a_constant_of_one_name_compute_each_with_its_own() {
    let (doubling, tripling) = (
        Host::new().with_native(module(2.0)),
        Host::new().with_native(module(3.0)),
    );
    let (twice, thrice) = (provided(&doubling, PROGRAM), provided(&tripling, PROGRAM));
    assert_eq!((number_of(&twice), number_of(&thrice)), (10.0, 15.0));
    let constant = "use m;\nx = given (a: Num);\nprovide m.f";
    assert_ne!(provided(&doubling, constant), provided(&tripling, constant));
}

#[test]
fn one_host_gives_the_same_builtin_each_time() {
    let host = Host::new().with_native(module(2.0));
    let constant = "use m;\nx = given (a: Num);\nprovide m.f";
    let (first, second) = (provided(&host, constant), provided(&host, constant));
    assert_eq!(first, second);
    assert_eq!(first.address(), second.address());
}
