//! Reduction tests: a source text and the normal form it must print as.

use nagelfluh::{
    kernel::{Checker, Int, Lit, Param, Term, Tup},
    parse::parse,
};

/// A term with no normal form.
const OMEGA: &str = "((x => x x) (x => x x))";

/// Checks every `(source, normal form)` case and reports all failures at once.
#[track_caller]
fn check(cases: &[(&str, &str)]) {
    let mut failures = Vec::new();
    for (src, want) in cases {
        let got = parse(src).map(|t| t.map(|t| checked(&t)));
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

/// The normal form of a term that checks, or `type error: ` and the checker's message.
fn checked(term: &Term) -> String {
    match Checker::new().infer(term) {
        Ok(_) => term.clone().reduce().to_string(),
        Err(error) => format!("type error: {error}"),
    }
}

#[test]
fn literals() {
    check(&[
        ("42", "42"),
        ("0", "0"),
        ("\"hi\"", "\"hi\""),
        ("\"\"", "\"\""),
    ]);
}

#[test]
fn beta() {
    check(&[
        (
            "x => x",
            "type error: type of x unknown; write (x : type) =>",
        ),
        (
            "x => y => x",
            "type error: type of x unknown; write (x : type) =>",
        ),
        ("(x => x) 1", "1"),
        ("(x => \"c\") 1", "\"c\""),
        ("(x => x x) 1", "type error: expected a function, found Nat"),
        (
            "(x => y => x) 1",
            "type error: type of y unknown; write (y : type) =>",
        ),
        (
            "(x => y => y) 1",
            "type error: type of y unknown; write (y : type) =>",
        ),
        (
            "(x => y => x) 1 2",
            "type error: type of y unknown; write (y : type) =>",
        ),
        (
            "(x => y => y) 1 2",
            "type error: type of y unknown; write (y : type) =>",
        ),
        // The other spelling of the arrow.
        (
            "(x ↦ y ↦ x) 1 2",
            "type error: type of y unknown; write (y : type) =>",
        ),
        // Redexes under a binder and inside an argument are reduced too.
        (
            "x => (y => y) x",
            "type error: type of x unknown; write (x : type) =>",
        ),
        (
            "f => (x => f x) 3",
            "type error: type of f unknown; write (f : type) =>",
        ),
        (
            "f => f ((x => x) 1)",
            "type error: type of f unknown; write (f : type) =>",
        ),
        // A redex that only appears after another one fired.
        (
            "(f => f 1) (x => x)",
            "type error: type of x unknown; write (x : type) =>",
        ),
    ]);
}

#[test]
fn de_bruijn_indices() {
    check(&[
        // The argument moves under more binders, so its variables are raised.
        (
            "x => (a => b => a) x",
            "type error: type of x unknown; write (x : type) =>",
        ),
        (
            "x => (a => b => b) x",
            "type error: type of x unknown; write (x : type) =>",
        ),
        (
            "y => (x => a => b => x) y",
            "type error: type of y unknown; write (y : type) =>",
        ),
        // A binder goes away, so the variables bound outside it are lowered.
        (
            "z => (x => z) 1",
            "type error: type of z unknown; write (z : type) =>",
        ),
        (
            "z => y => (x => z) 1",
            "type error: type of z unknown; write (z : type) =>",
        ),
        (
            "z => (x => y => z) 1",
            "type error: type of z unknown; write (z : type) =>",
        ),
        // A name that is bound twice refers to the inner binder.
        (
            "x => x => x",
            "type error: type of x unknown; write (x : type) =>",
        ),
        // Church numerals: 2 + 1.
        (
            "(m => n => f => x => m f (n f x)) (f => x => f (f x)) (f => x => f x)",
            "type error: type of f unknown; write (f : type) =>",
        ),
    ]);
}

#[test]
fn unused_arguments_are_not_reduced() {
    check(&[
        (
            &format!("(x => 0) {OMEGA}"),
            "type error: type of x unknown; write (x : type) =>",
        ),
        (
            &format!("(x => y => y) {OMEGA}"),
            "type error: type of x unknown; write (x : type) =>",
        ),
        (
            &format!("(1, {OMEGA}).0"),
            "type error: type of x unknown; write (x : type) =>",
        ),
        (
            &format!("(x => x.0) (1, {OMEGA})"),
            "type error: type of x unknown; write (x : type) =>",
        ),
    ]);
}

#[test]
fn tuples() {
    check(&[
        ("()", "()"),
        ("1, 2", "(1, 2)"),
        ("(1, 2)", "(1, 2)"),
        ("(1, (2, 3))", "(1, 2, 3)"),
        ("((1))", "1"),
        ("((x => x) 1, 2)", "(1, 2)"),
        (
            "(x => (x, \"s\")) 1",
            "type error: expected a number or a box, found Text",
        ),
        // A λ body reaches past the comma, application does not.
        (
            "x => x, 1",
            "type error: type of x unknown; write (x : type) =>",
        ),
        (
            "f => x => y => f x.0, y",
            "type error: type of f unknown; write (f : type) =>",
        ),
    ]);
}

#[test]
fn projection() {
    check(&[
        ("(1, 2).0", "1"),
        ("(1, 2).1", "2"),
        (
            "((1, 2), 3).0.1",
            "type error: expected an index below 1, found 1",
        ),
        ("(p => p.1) (1, 2)", "2"),
        // The index is a term and gets reduced.
        (
            "(i => (7, 8).i) 0",
            "type error: expected a record with i, found Num 2",
        ),
        ("(7, 8).((x => x) 1)", "8"),
        // The projected element is reduced.
        ("(1, (x => x) 2).1", "2"),
    ]);
}

#[test]
fn stuck_terms_stay() {
    check(&[
        ("1 2", "type error: expected a function, found Nat"),
        ("(1, 2) 3", "type error: expected a function, found Num 2"),
        ("(1, 2).5", "type error: expected an index below 2, found 5"),
        ("(1, 2).(\"a\")", "type error: expected Nat, found Text"),
        ("().0", "type error: expected an index below 0, found 0"),
        ("1.0", "1.0"),
        (
            "(x => x).0",
            "type error: type of x unknown; write (x : type) =>",
        ),
        // The parts of a stuck term are still reduced.
        (
            "p => p.((x => x) 0)",
            "type error: type of p unknown; write (p : type) =>",
        ),
        (
            "((x => x) 1) ((x => x) 2)",
            "type error: expected a function, found Nat",
        ),
    ]);
}

#[test]
fn terms_compare_by_structure() {
    let reduced = |src: &str| parse(src).unwrap().unwrap().reduce();
    assert_eq!(reduced("(x => x) 1"), Term::new(Int(1), ()));
    let s = || Term::new(Lit("s".into()), ());
    assert_eq!(
        reduced("(x => (x, x)) \"s\""),
        Term::new(Tup, vec![s(), s()])
    );
    assert_eq!(reduced("x => y => x"), reduced("a => b => a"));
    assert_ne!(reduced("x => y => x"), reduced("x => y => y"));
    assert_ne!(reduced("1"), reduced("\"1\""));
    assert_ne!(Term::new(Int(0), ()), Term::new(Param(0), ()));
}

#[test]
fn bad_input_is_rejected() {
    assert_eq!(parse(""), Ok(None));
    for src in [
        "foo",
        "x =>",
        "x -> x",
        "x |-> x",
        "(1, 2",
        "1,",
        "\"abc",
        "99999999999999999999",
        "x => y",
    ] {
        assert!(parse(src).is_err(), "parsed: {src}");
    }
}
