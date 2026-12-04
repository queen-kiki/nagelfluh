//! `iterate n f z`: unrolling against a loop in Rust; its three behaviours (a known count, a
//! count that is a type, a count not known yet); the bound and wrong counts; the type of the
//! state in a check, widened and then stable or not; and staging through a loop: run on
//! unknowns, fill the values in, same as the run on values.

use nagelfluh::{
    builtin::widen,
    kernel::{
        FindingKind, Identities, Literal, MAX_UNROLL, Number, Term, Unknown, alternatives, field,
        number, same, substitute, tuple,
    },
    parse::{Parsed, Supply, core_environment, evaluate_parsed, parse_term, print},
};
use proptest::prelude::*;

/// Generated cases per property.
const CASES: u32 = 256;
/// Counts the properties try, from 0.
const MOST_STEPS: usize = 20;

fn parsed(source: &str) -> Parsed {
    parse_term(source, &core_environment()).unwrap()
}

/// The value printed and the findings' kinds of `source` run with `supply`.
fn ran(source: &str, supply: Supply) -> (String, Vec<FindingKind>) {
    let ran = evaluate_parsed(&parsed(source), supply).unwrap();
    let kinds = ran.findings.iter().map(|f| f.kind.clone()).collect();
    (ran.value.map_or("stopped".into(), |v| print(&v)), kinds)
}

fn value(source: &str) -> (String, Vec<FindingKind>) {
    ran(source, Supply::Values(&[]))
}

fn checked(source: &str) -> (String, Vec<FindingKind>) {
    ran(source, Supply::Types)
}

fn staged(source: &str) -> (String, Vec<FindingKind>) {
    ran(source, Supply::Unknowns(&mut Identities::new()))
}

fn as_number(printed: &str) -> f64 {
    printed
        .parse()
        .unwrap_or_else(|_| panic!("{printed} is not a number"))
}

/// `x * a + b`, as the builtins compute it: in `f32`, each result widened.
fn affine(x: f64, a: f64, b: f64) -> f64 {
    let product = widen(x as f32 * a as f32);
    widen(product as f32 + b as f32)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(CASES))]

    #[test]
    fn unrolling_is_the_loop(
        steps in 0..MOST_STEPS,
        a in (-8i32..8).prop_map(|k| f64::from(k) / 4.0),
        b in (-8i32..8).prop_map(|k| f64::from(k) / 4.0),
        start in (-8i32..8).prop_map(|k| f64::from(k) / 4.0),
    ) {
        let source = format!("iterate {steps}.0 ((x :: Num) => x * ({a:?}) + ({b:?})) ({start:?})");
        let (got, findings) = value(&source);
        prop_assert!(findings.is_empty(), "{findings:?}");
        let want = (0..steps).fold(start, |x, _| affine(x, a, b));
        prop_assert_eq!(as_number(&got), want, "{}", source);
    }
}

#[test]
fn zero_steps_is_the_state_of_any_shape() {
    let (got, findings) = value("iterate 0.0 ((x :: Num) => x) (a: 1.0, b: \"text\")");
    assert!(findings.is_empty(), "{findings:?}");
    assert_eq!(got, "a: 1.0, b: \"text\"");
}

#[test]
fn a_known_count_over_unknowns_unrolls_to_computed_values() {
    let (got, findings) = staged("in = given (x: Num); iterate 2.0 ((x :: Num) => x * x) in.x");
    assert!(findings.is_empty(), "{findings:?}");
    assert!(!got.contains("loop"), "{got}");
    assert_eq!(got.matches('*').count(), 2, "{got}");
}

#[test]
fn a_count_that_is_a_type_gives_the_type_of_the_state() {
    let source = "in = given (n: Num, z: Num); iterate in.n ((x :: Num) => x * 2.0) in.z";
    let (got, findings) = checked(source);
    assert!(findings.is_empty(), "{findings:?}");
    assert_eq!(got, "Num");
}

#[test]
fn a_count_not_known_yet_is_a_loop() {
    let source = "in = given (n: Num, z: Num); iterate (floor in.n) ((x :: Num) => x * 2.0) in.z";
    let (got, findings) = staged(source);
    assert!(findings.is_empty(), "{findings:?}");
    assert!(got.starts_with("(loop.0"), "{got}");
}

#[test]
fn counts_above_the_bound_are_a_finding() {
    let above = MAX_UNROLL + 1;
    let (got, findings) = value(&format!("iterate {above}.0 ((x :: Num) => x) 0.0"));
    assert_eq!(got, "!");
    assert_eq!(findings, [FindingKind::TooManySteps { limit: MAX_UNROLL }]);
    let (got, findings) = value(&format!("iterate {MAX_UNROLL}.0 ((x :: Num) => x) 0.0"));
    assert_eq!((got.as_str(), findings), ("0.0", vec![]));
}

#[test]
fn a_count_not_whole_or_negative_is_a_finding() {
    for count in ["2.5", "(-1.0)"] {
        let (got, findings) = value(&format!("iterate {count} ((x :: Num) => x) 0.0"));
        assert_eq!(got, "!");
        assert_eq!(findings, [FindingKind::CountNotWhole], "{count}");
    }
    let (_, findings) = value("iterate \"three\" ((x :: Num) => x) 0.0");
    assert_eq!(findings, [FindingKind::CountNotANumber]);
}

#[test]
fn a_step_that_changes_the_shape_of_the_state_is_a_finding() {
    let source = "in = given (n: Num, z: Num); iterate (floor in.n) ((x :: Num) => (x, x)) in.z";
    let (_, findings) = checked(source);
    assert!(findings.contains(&FindingKind::StepWidens), "{findings:?}");
    let (got, findings) = staged(source);
    assert_eq!(got, "!");
    assert_eq!(findings, [FindingKind::LoopShapeChanges]);
}

#[test]
fn a_loop_state_of_other_than_numbers_is_a_finding() {
    let source = "in = given (n: Num); iterate (floor in.n) ((x :: Text) => x) \"a\"";
    let (got, findings) = staged(source);
    assert_eq!(got, "!");
    assert_eq!(findings, [FindingKind::LoopStateNotNumbers]);
}

#[test]
fn a_step_that_widens_once_and_is_then_stable_checks() {
    let source = "in = given (n: Num); iterate in.n ((x :: Num) => x * 0.0) 1.0";
    let (got, findings) = checked(source);
    assert!(findings.is_empty(), "{findings:?}");
    assert_eq!(got, "1.0@1 | 0.0@1");
}

#[test]
fn a_counter_from_a_literal_checks_as_num() {
    let source = "in = given (n: Num); iterate in.n ((x :: Num) => x + 1.0) 0.0";
    let (got, findings) = checked(source);
    assert!(findings.is_empty(), "{findings:?}");
    assert_eq!(got, "Num");
}

#[test]
fn a_state_type_that_is_not_stable_is_reported_at_the_iterate() {
    let source = "in = given (n: Num); iterate in.n ((x :: Num) => (x, x)) 0.0";
    let program = parsed(source);
    let ran = evaluate_parsed(&program, Supply::Types).unwrap();
    let widens: Vec<_> = ran
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::StepWidens)
        .collect();
    assert_eq!(widens.len(), 1, "{:?}", ran.findings);
    let span = program.span(widens[0].place.unwrap()).unwrap();
    assert_eq!(&source[span], "iterate in.n ((x :: Num) => (x, x)) 0.0");
}

/// The identities of the unknowns of `given`, in order.
fn identities(given: &Term) -> Vec<u64> {
    let mut found = Vec::new();
    collect_identities(given, &mut found);
    found
}

fn collect_identities(term: &Term, into: &mut Vec<u64>) {
    for atom in alternatives(term).into_iter().flatten() {
        if let Some((unknown, ())) = atom.get::<Unknown>() {
            into.push(unknown.identity);
        }
        atom.clone().map_children(&mut |child| {
            collect_identities(&child, into);
            child
        });
    }
}

const LOOPED: &str = "in = given (n: Num, a: Num, z: (Num, Num));
    f = (s :: (p: (Num, Num), d: Num)) => (p: s.p * in.a + (1.0, s.d), d: s.d * 0.5);
    r = iterate (floor in.n) f (p: in.z, d: 1.0);
    r.p.0 + r.p.1 * r.d";

proptest! {
    #![proptest_config(ProptestConfig::with_cases(CASES))]

    #[test]
    fn staging_through_a_loop_gives_the_run_on_values(
        steps in 0..MOST_STEPS,
        a in (-8i32..8).prop_map(|k| f64::from(k) / 4.0),
        z in prop::array::uniform2((-8i32..8).prop_map(|k| f64::from(k) / 4.0)),
    ) {
        let program = parsed(LOOPED);
        let givens = nagelfluh::parse::unknowns_of_givens(&program, &mut Identities::new()).unwrap();
        let staged = evaluate_parsed(&program, Supply::Values(&givens)).unwrap();
        prop_assert!(staged.findings.is_empty(), "{:?}", staged.findings);
        let staged = staged.value.unwrap();
        prop_assert!(print(&staged).contains("loop"));

        let numbers = [steps as f64, a, z[0], z[1]].map(|x| number(x, 0));
        let filling: Vec<(u64, Term)> =
            identities(&givens[0]).into_iter().zip(numbers.iter().cloned()).collect();
        let filled = substitute(&staged, &filling).unwrap();

        let pair = tuple(&numbers[2..]).unwrap();
        let input = tuple(&[
            field("n", 0, &numbers[0]).unwrap(),
            field("a", 0, &numbers[1]).unwrap(),
            field("z", 0, &pair).unwrap(),
        ])
        .unwrap();
        let on_values = evaluate_parsed(&program, Supply::Values(&[input])).unwrap();
        let on_values = on_values.value.unwrap();
        prop_assert!(same(&filled, &on_values), "{} staged, {} run", filled, on_values);
        prop_assert!(filled.get::<Literal<Number>>().is_some());
    }
}

#[test]
fn a_loop_stays_a_loop_while_its_count_is_not_known() {
    let program = parsed(LOOPED);
    let givens = nagelfluh::parse::unknowns_of_givens(&program, &mut Identities::new()).unwrap();
    let staged = evaluate_parsed(&program, Supply::Values(&givens)).unwrap();
    let staged = staged.value.unwrap();
    let a = identities(&givens[0])[1];
    let filled = substitute(&staged, &[(a, number(2.0, 0))]).unwrap();
    let loops = alternatives(&filled)
        .into_iter()
        .flatten()
        .any(|atom| print(&atom).contains("loop"));
    assert!(loops, "{filled}");
}
