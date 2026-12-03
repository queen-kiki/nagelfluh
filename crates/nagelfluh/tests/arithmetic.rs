//! Reduction tests for floats, builtins, operators, definitions and givens: a source text and
//! the normal form it must print as.

use nagelfluh::{
    environment::Environment,
    kernel::{Checker, Term},
    parse::{parse, parse_in},
};

/// Checks every `(source, normal form)` case and reports all failures at once.
#[track_caller]
fn check(cases: &[(&str, &str)]) {
    let environment = Environment::new(&["bass".to_string()]);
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
fn floats() {
    check(&[("1.5", "1.5"), ("0.25", "0.25"), ("(x => x) 2.0", "2.0")]);
}

#[test]
fn folding() {
    check(&[
        ("add 1.0 2.0", "3.0"),
        ("1 + 2", "3"),
        ("sqrt 16.0", "4.0"),
        ("max 1.0 (neg 3.0)", "1.0"),
        ("clamp 5.0 0.0 1.0", "1.0"),
        ("length (3.0, 4.0)", "5.0"),
        ("dot (1.0, 2.0) (3.0, 4.0)", "11.0"),
        ("normalize (0.0, 2.0)", "(0.0, 1.0)"),
        ("mod (neg 1.0) 3.0", "2.0"),
        // A builtin applied one argument at a time is a function until it has them all.
        (
            "(f => f 2.0) (mul 3.0)",
            "type error: mul needs 2 arguments, given 1",
        ),
    ]);
}

#[test]
fn precedence() {
    check(&[
        ("1 + 2 * 3", "7"),
        ("(1 + 2) * 3", "9"),
        ("8 / 4 / 2", "1.0"),
        ("1 - 2 - 3", "-4.0"),
        ("-2 * 3", "-6.0"),
        ("- -2", "2.0"),
        ("2 * -3", "-6.0"),
        // Application binds tighter than any operator.
        ("sqrt 4.0 + 1", "3.0"),
        ("(x : Num 1) => x + 1", "λ. add(0, 1)"),
    ]);
}

#[test]
fn stuck_arithmetic_over_givens() {
    check(&[
        ("t", "t"),
        ("t + 1.0", "add(t, 1.0)"),
        ("sin (t * 2.0)", "sin(mul(t, 2.0))"),
        ("bass t * 2.0", "mul(bass(t), 2.0)"),
        // A builtin whose arguments are not all numbers keeps the ones that are folded.
        ("t + (1.0 + 2.0)", "add(t, 3.0)"),
        ("p.0", "p.x"),
        ("length p", "length((p.x, p.y, p.z))"),
        ("max t", "type error: max needs 2 arguments, given 1"),
    ]);
}

#[test]
fn tuples_flatten_and_distribute() {
    check(&[
        ("(1.0, (2.0, 3.0))", "(1.0, 2.0, 3.0)"),
        ("(p, 1.0)", "(p.x, p.y, p.z, 1.0)"),
        ("(p, 1.0).3", "1.0"),
        ("(1.0, 2.0) + (3.0, 4.0)", "(4.0, 6.0)"),
        ("(1.0, 2.0) * 2.0", "(2.0, 4.0)"),
        ("p * 2.0", "(mul(p.x, 2.0), mul(p.y, 2.0), mul(p.z, 2.0))"),
        ("(p - (1.0, 0.0, 0.0)).1", "sub(p.y, 0.0)"),
        ("abs p", "(abs(p.x), abs(p.y), abs(p.z))"),
    ]);
}

#[test]
fn definitions() {
    check(&[
        ("r = 2.0; r * r", "4.0"),
        ("a = 1.0; b = a + 1.0; a + b", "3.0"),
        ("square = (x : Num 1) => x * x; square 3.0", "9.0"),
        (
            "sphere = (r : Num 1) => length p - r; sphere 1.0",
            "sub(length((p.x, p.y, p.z)), 1.0)",
        ),
        // Later definitions shadow earlier ones; a definition may sit in a λ body.
        ("a = 1.0; a = 2.0; a", "2.0"),
        (
            "f : Num 1 -> Num 1 = x => y = x * 2.0; y + 1.0; f 1.0",
            "3.0",
        ),
        // A definition may shadow a builtin; operators still mean the builtin.
        (
            "add : Num 1 -> Num 1 -> Num 1 = x => y => 0.0; add 1.0 2.0 + 1.0",
            "1.0",
        ),
    ]);
}

#[test]
fn iterate_with_a_literal_count_unrolls() {
    check(&[
        ("iterate 2 (x => x * 2.0) 1.0", "4.0"),
        // Above `MAX_UNROLL` a literal count stays a loop.
        (
            "iterate 3 (x => x * 2.0) t",
            "mul(mul(mul(t, 2.0), 2.0), 2.0)",
        ),
        ("iterate 0 (x => x * 2.0) t", "t"),
        (
            "iterate 2 (x => x * x) t",
            "mul($1, $1) where $1 = mul(t, t)",
        ),
        ("iterate 2 (z => (z.1, z.0 + z.1)) (0.0, 1.0)", "(1.0, 2.0)"),
        (
            "iterate (count t) (x => x * 2.0) 1.0",
            "iterate(count(t), λ. mul(0, 2.0), 1.0)",
        ),
    ]);
}

#[test]
fn filters_and_features_stay_stuck() {
    check(&[
        ("smooth 0.1 bass t", "smooth(0.1, λ. bass(0), t)"),
        (
            "envelope 0.01 0.2 (s => bass s * 2.0) t",
            "envelope(0.01, 0.2, λ. mul(bass(0), 2.0), t)",
        ),
    ]);
}

#[test]
fn names_are_hints() {
    let reduced = |src: &str| parse(src).unwrap().unwrap().reduce();
    assert_eq!(reduced("x => y => x"), reduced("a => b => a"));
    assert_eq!(reduced("1.0 + t"), reduced("add 1.0 t"));
    assert_ne!(reduced("x => x + 1.0"), reduced("x => x - 1.0"));
    let _: Term = reduced("t");
}

#[test]
fn bad_input_is_rejected() {
    for src in ["1.0 +", "a = 1.0", "a = 1.0;", "* 2.0", "bass t", "x = ; x"] {
        assert!(parse(src).is_err(), "parsed: {src}");
    }
}
