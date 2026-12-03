//! Reduction tests: a source text and the normal form it must print as.

use nagelfluh::{
    kernel::{Int, Lit, Param, Term, Tup},
    parse::parse,
};

/// A term with no normal form.
const OMEGA: &str = "((x => x x) (x => x x))";

/// Checks every `(source, normal form)` case and reports all failures at once.
#[track_caller]
fn check(cases: &[(&str, &str)]) {
    let mut failures = Vec::new();
    for (src, want) in cases {
        let got = parse(src).map(|t| t.reduce().to_string());
        if got.as_deref() != Ok(*want) {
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
        ("x => x", "λ. 0"),
        ("x => y => x", "λ. λ. 1"),
        ("(x => x) 1", "1"),
        ("(x => \"c\") 1", "\"c\""),
        ("(x => x x) 1", "[1 1]"),
        ("(x => y => x) 1", "λ. 1"),
        ("(x => y => y) 1", "λ. 0"),
        ("(x => y => x) 1 2", "1"),
        ("(x => y => y) 1 2", "2"),
        // The other spelling of the arrow.
        ("(x ↦ y ↦ x) 1 2", "1"),
        // Redexes under a binder and inside an argument are reduced too.
        ("x => (y => y) x", "λ. 0"),
        ("f => (x => f x) 3", "λ. [0 3]"),
        ("f => f ((x => x) 1)", "λ. [0 1]"),
        // A redex that only appears after another one fired.
        ("(f => f 1) (x => x)", "1"),
    ]);
}

#[test]
fn de_bruijn_indices() {
    check(&[
        // The argument moves under more binders, so its variables are raised.
        ("x => (a => b => a) x", "λ. λ. 1"),
        ("x => (a => b => b) x", "λ. λ. 0"),
        ("y => (x => a => b => x) y", "λ. λ. λ. 2"),
        // A binder goes away, so the variables bound outside it are lowered.
        ("z => (x => z) 1", "λ. 0"),
        ("z => y => (x => z) 1", "λ. λ. 1"),
        ("z => (x => y => z) 1", "λ. λ. 1"),
        // A name that is bound twice refers to the inner binder.
        ("x => x => x", "λ. λ. 0"),
        // Church numerals: 2 + 1.
        (
            "(m => n => f => x => m f (n f x)) (f => x => f (f x)) (f => x => f x)",
            "λ. λ. [1 [1 [1 0]]]",
        ),
    ]);
}

#[test]
fn unused_arguments_are_not_reduced() {
    check(&[
        (&format!("(x => 0) {OMEGA}"), "0"),
        (&format!("(x => y => y) {OMEGA}"), "λ. 0"),
        (&format!("(1, {OMEGA}).0"), "1"),
        (&format!("(x => x.0) (1, {OMEGA})"), "1"),
    ]);
}

#[test]
fn tuples() {
    check(&[
        ("()", "()"),
        ("1, 2", "(1, 2)"),
        ("(1, 2)", "(1, 2)"),
        ("(1, (2, 3))", "(1, (2, 3))"),
        ("((1))", "1"),
        ("((x => x) 1, 2)", "(1, 2)"),
        ("(x => (x, \"s\")) 1", "(1, \"s\")"),
        // A λ body reaches past the comma, application does not.
        ("x => x, 1", "λ. (0, 1)"),
        ("f => x => y => f x.0, y", "λ. λ. λ. ([2 proj(1, 0)], 0)"),
    ]);
}

#[test]
fn projection() {
    check(&[
        ("(1, 2).0", "1"),
        ("(1, 2).1", "2"),
        ("((1, 2), 3).0.1", "2"),
        ("(p => p.1) (1, 2)", "2"),
        // The index is a term and gets reduced.
        ("(i => (7, 8).i) 0", "7"),
        ("(7, 8).((x => x) 1)", "8"),
        // The projected element is reduced.
        ("(1, (x => x) 2).1", "2"),
    ]);
}

#[test]
fn stuck_terms_stay() {
    check(&[
        ("1 2", "[1 2]"),
        ("(1, 2) 3", "[(1, 2) 3]"),
        ("(1, 2).5", "proj((1, 2), 5)"),
        ("(1, 2).(\"a\")", "proj((1, 2), \"a\")"),
        ("().0", "proj((), 0)"),
        ("1.0", "proj(1, 0)"),
        ("(x => x).0", "proj(λ. 0, 0)"),
        // The parts of a stuck term are still reduced.
        ("p => p.((x => x) 0)", "λ. proj(0, 0)"),
        ("((x => x) 1) ((x => x) 2)", "[1 2]"),
    ]);
}

#[test]
fn terms_compare_by_structure() {
    let reduced = |src: &str| parse(src).unwrap().reduce();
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
    for src in [
        "",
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
