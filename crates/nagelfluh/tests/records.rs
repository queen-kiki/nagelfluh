//! Boxes and records: a source text and the normal form it prints as, or the type error.

use nagelfluh::{
    environment::Environment,
    kernel::{Checker, Term},
    parse::parse_in,
};

#[track_caller]
fn check(cases: &[(&str, &str)]) {
    let environment = Environment::new(&[]);
    let mut failures = Vec::new();
    for (src, want) in cases {
        let got = parse_in(src, &environment).map(|t| t.map(|t| checked(&t)));
        if got != Ok(Some(want.to_string())) {
            failures.push(format!("{src}\n    want {want}\n    got  {got:?}"));
        }
    }
    assert!(
        failures.is_empty(),
        "{} wrong:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// The normal form of a term that checks, or `type error: ` and the message.
fn checked(term: &Term) -> String {
    match Checker::new().infer(term) {
        Ok(_) => term.clone().reduce().to_string(),
        Err(error) => format!("type error: {error}"),
    }
}

#[test]
fn a_box_keeps_a_tuple_from_flattening() {
    check(&[
        ("{1.0}", "{1.0}"),
        ("(1.0, {2.0, 3.0})", "(1.0, {(2.0, 3.0)})"),
        ("(1.0, (2.0, 3.0))", "(1.0, 2.0, 3.0)"),
        ("unbox {2.0, 3.0}", "(2.0, 3.0)"),
    ]);
}

#[test]
fn a_label_projection_gives_the_contents_and_a_position_the_box() {
    check(&[
        ("(x: 1.0, y: 2.0).y", "2.0"),
        ("(x: (1.0, 2.0), y: 3.0).x", "(1.0, 2.0)"),
        ("(x: 1.0, y: 2.0).1", "y: 2.0"),
        ("(1.0, {2.0}).1", "{2.0}"),
        ("unbox (x: 1.0, y: 2.0).1", "2.0"),
        // Bare atoms may stand beside labelled boxes.
        ("(1.0, x: 2.0).x", "2.0"),
        ("(p, x: 2.0).3", "x: 2.0"),
    ]);
}

#[test]
fn record_types_are_tuples_of_labelled_types_in_order() {
    check(&[
        (
            "r : (x: Num 1, y: Num 3) = (x: 1.0, y: p); r.y",
            "(p.x, p.y, p.z)",
        ),
        (
            "r : (y: Num 3, x: Num 1) = (x: 1.0, y: p); r.y",
            "type error: expected (y: Num 3, x: Num 1), found (x: Num 1, y: Num 3)",
        ),
        (
            "(x: 1.0).y",
            "type error: expected a record with y, found x: Num 1",
        ),
        (
            "(x: 1.0, x: 2.0)",
            "type error: label x twice makes a sum; sums are not built",
        ),
    ]);
}

#[test]
fn a_record_may_hold_functions() {
    check(&[
        (
            "fs = (double: ((x : Num 1) => x * 2.0), one: 1.0); fs.double 3.0",
            "6.0",
        ),
        ("{(x : Num 1) => x}", "{λ. 0}"),
    ]);
}

#[test]
fn a_record_is_a_loop_state() {
    check(&[(
        "iterate 2 (s => (a: s.a + s.b, b: s.b)) (a: t, b: 1.0)",
        "(a: add(add(t, 1.0), 1.0), b: 1.0)",
    )]);
}
