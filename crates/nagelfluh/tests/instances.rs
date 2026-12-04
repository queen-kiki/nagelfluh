//! A computed unknown is made with one instance of a primitive: two hosts whose modules each
//! have a constant of one name give different nodes, each computing with its own; one host
//! building the same program twice gives the same node.

use std::sync::Arc;

use nagelfluh::{
    host::Host,
    kernel::{Identities, Literal, Number, Term, number, substitute},
    parse::{Supply, core_environment, evaluate_parsed, parse_file, unknowns_of_givens},
};
use nagelfluh_module::{
    ColourRole, Constant, Control, Declaration, Kind, Module, Parameter, Realisations, Type, Value,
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
            colour: ColourRole::Number,
        }],
    }
}

/// `PROGRAM` run on an unknown `a`, which is unknown 0 in every run.
fn on_unknown(host: &Host) -> Term {
    let parsed = parse_file(PROGRAM, &core_environment(), host).unwrap();
    let givens = unknowns_of_givens(&parsed, &mut Identities::new()).unwrap();
    let ran = evaluate_parsed(&parsed, Supply::Values(&givens)).unwrap();
    ran.value.unwrap()
}

fn filled(value: &Term, a: f64) -> f64 {
    let known = substitute(value, &[(0, number(a, 0))]).unwrap();
    known.get::<Literal<Number>>().unwrap().0.value.0
}

#[test]
fn two_hosts_with_a_constant_of_one_name_give_different_unknowns() {
    let (doubling, tripling) = (
        Host::new().with_native(module(2.0)),
        Host::new().with_native(module(3.0)),
    );
    let (twice, thrice) = (on_unknown(&doubling), on_unknown(&tripling));
    assert_ne!(twice, thrice);
    assert_eq!((filled(&twice, 5.0), filled(&thrice, 5.0)), (10.0, 15.0));
}

#[test]
fn one_host_building_a_program_twice_gives_one_unknown() {
    let host = Host::new().with_native(module(2.0));
    let (first, second) = (on_unknown(&host), on_unknown(&host));
    assert_eq!(first, second);
    assert_eq!(first.address(), second.address());
}
