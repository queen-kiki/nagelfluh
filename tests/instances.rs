//! A builtin is one instance of its primitive per host: two hosts whose modules each have a
//! builtin of one name give different builtins, each computing with its own; one host gives the
//! same builtin each time.

use nagelfluh::{
    host::Host,
    kernel::{Literal, Number, Term, number},
    native::NativeModule,
    parse::{Supply, core_environment, evaluate_parsed, parse_file},
};

mod support;

use support::native::times;

const PROGRAM: &str = "use m;\nx = given (a: Num);\nprovide m.f x.a";

/// A module `m` whose builtin `f` multiplies its number by `factor`.
fn module(factor: f64) -> NativeModule {
    NativeModule {
        name: "m".into(),
        members: vec![times("f", factor)],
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
fn two_hosts_with_a_builtin_of_one_name_compute_each_with_its_own() {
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
