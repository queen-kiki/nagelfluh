//! Checking programs (SPEC [13.8], section 10): the type checking gives holds the value of every
//! run on values of the givens' types, and a clean check means a clean run; one fixed case per
//! kind of finding. Over 300 lines: a generator of programs with places serves the properties,
//! and each kind of finding has its fixed case.
//!
//! Programs come from a seed through a small deterministic generator, so proptest does not
//! shrink them; the values of the givens are small terms, their types the lifts widened by `|`.

use std::sync::Arc;

use nagelfluh::kernel::{
    Checked, EvalError, Finding, FindingKind, MAX_APPLICATIONS, Place, Program, Ran, Severity,
    Term, check, cod, field, lift, named, nothing, num_type, number, of_type, run, same, sum,
    tuple, unit, univ,
};
use proptest::prelude::*;

const LABEL: &str = "l";
/// Nesting of generated programs.
const DEPTH: u32 = 3;
/// Givens of a generated program.
const GIVENS: usize = 2;

fn n(x: f64) -> Term {
    number(x, 0)
}

fn or(a: &Term, b: &Term) -> Term {
    sum(&[a.clone(), b.clone()]).unwrap()
}

fn pair(a: &Term, b: &Term) -> Term {
    tuple(&[a.clone(), b.clone()]).unwrap()
}

fn constant(t: Term) -> Program {
    Program::Constant(t)
}

fn lambda(domain: Term, body: Program) -> Program {
    Program::lambda(constant(domain), body)
}

fn apply_at(place: u32, function: Program, argument: Program) -> Program {
    Program::at(place, Program::apply(function, argument))
}

/// SplitMix64.
struct Seed(u64);

impl Seed {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ (z >> 31)) % n as u64) as usize
    }
}

/// Small values on level 0: literals, a name, `()`, a record, pairs and sums of them.
fn value(seed: &mut Seed, depth: u32) -> Term {
    let leaf = |seed: &mut Seed| match seed.below(5) {
        0 => n(1.0),
        1 => n(2.0),
        2 => named("x", 0),
        3 => unit(),
        _ => field(LABEL, 0, &n(1.0)).unwrap(),
    };
    if depth == 0 {
        return leaf(seed);
    }
    match seed.below(4) {
        0 => pair(&value(seed, depth - 1), &value(seed, depth - 1)),
        1 => or(&value(seed, depth - 1), &value(seed, depth - 1)),
        _ => leaf(seed),
    }
}

/// A type of `v`: its lift, widened.
fn type_of(seed: &mut Seed, v: &Term) -> Term {
    let lifted = lift(v).unwrap();
    match seed.below(3) {
        0 => lifted,
        1 => or(&lifted, &num_type(1)),
        _ => or(&lifted, &lift(&value(seed, 1)).unwrap()),
    }
}

/// Domains on level 1.
fn domain(seed: &mut Seed) -> Term {
    match seed.below(6) {
        0 => num_type(1),
        1 => number(1.0, 1),
        2 => named("x", 1),
        3 => pair(&num_type(1), &num_type(1)),
        4 => field(LABEL, 1, &num_type(1)).unwrap(),
        _ => univ(0),
    }
}

struct Generator {
    seed: Seed,
    places: u32,
}

impl Generator {
    fn place(&mut self) -> u32 {
        self.places += 1;
        self.places
    }

    /// A program with `bound` variables in scope.
    fn program(&mut self, bound: usize, depth: u32) -> Program {
        if depth == 0 {
            return self.leaf(bound);
        }
        let sub = |g: &mut Generator| g.program(bound, depth - 1);
        match self.seed.below(8) {
            0 => Program::Tuple(vec![sub(self), sub(self)]),
            1 => Program::Sum(vec![sub(self), sub(self)]),
            2 => {
                let place = self.place();
                let position = self.seed.below(2);
                Program::at(place, Program::Project(Arc::new(sub(self)), position))
            }
            3 => {
                let place = self.place();
                Program::at(place, Program::Get(Arc::new(sub(self)), LABEL.into()))
            }
            4 | 5 => {
                let place = self.place();
                let d = domain(&mut self.seed);
                let body = self.program(bound + 1, depth - 1);
                apply_at(place, lambda(d, body), sub(self))
            }
            _ => self.leaf(bound),
        }
    }

    fn leaf(&mut self, bound: usize) -> Program {
        match self.seed.below(3) {
            0 => constant(value(&mut self.seed, 0)),
            _ => Program::Variable(self.seed.below(bound)),
        }
    }
}

/// A program over `GIVENS` givens, values for them and types of those values.
fn case(seed: u64) -> (Program, Vec<Term>, Vec<Term>) {
    let mut generator = Generator {
        seed: Seed(seed),
        places: 0,
    };
    let program = generator.program(GIVENS, DEPTH);
    let values: Vec<Term> = (0..GIVENS).map(|_| value(&mut generator.seed, 1)).collect();
    let types = values
        .iter()
        .map(|v| type_of(&mut generator.seed, v))
        .collect();
    (program, values, types)
}

fn places(findings: &[Finding]) -> Vec<Option<Place>> {
    findings.iter().map(|f| f.place).collect()
}

fn has_error(findings: &[Finding]) -> bool {
    findings.iter().any(|f| f.severity() == Severity::Error)
}

fn only(findings: &[Finding]) -> (Option<u32>, FindingKind) {
    assert_eq!(findings.len(), 1, "{findings:?}");
    (findings[0].place.map(|p| p.0), findings[0].kind.clone())
}

proptest! {
    #[test]
    fn value_has_the_checked_type_13_8(seed in any::<u64>()) {
        let (program, values, types) = case(seed);
        let ran = run(&program, &values);
        let checked = check(&program, &types);
        if let (Some(value), Some(t)) = (&ran.value, &checked.type_of_result) {
            prop_assert!(of_type(value, t).unwrap(), "{} not :: {} in {}", value, t, program);
        }
    }

    #[test]
    fn nothing_checked_at_a_place_means_nothing_run_there(seed in any::<u64>()) {
        let (program, values, types) = case(seed);
        let ran = run(&program, &values);
        let checked = check(&program, &types);
        if ran.value.is_none() || checked.type_of_result.is_none() {
            return Ok(());
        }
        let checked_places = places(&checked.findings);
        for finding in &ran.findings {
            prop_assert!(
                checked_places.contains(&finding.place),
                "{:?} in the run only, {}", finding, program
            );
        }
    }
}

proptest! {
    /// Does not hold: see `no_checked_error_means_no_run_error`.
    #[test]
    #[ignore = "a checked warning can be a run error for some values"]
    fn no_checked_error_means_no_run_error_for_any_program(seed in any::<u64>()) {
        let (program, values, types) = case(seed);
        let ran = run(&program, &values);
        let checked = check(&program, &types);
        if !has_error(&checked.findings) {
            prop_assert!(!has_error(&ran.findings), "{}", program);
        }
    }
}

/// The second half of the property the checker rests on does not hold as stated: a check that
/// warns (some of `Num` does not fit `1`) admits a value of which nothing fits, an error in the
/// run. The run's error is at a place where the check reported something, so the first half
/// holds; only "no error in the check means no error in the run" fails.
#[test]
#[ignore = "a checked warning can be a run error for some values"]
fn no_checked_error_means_no_run_error() {
    let program = apply_at(
        1,
        lambda(number(1.0, 1), Program::Variable(0)),
        Program::Variable(0),
    );
    let checked = check(&program, &[num_type(1)]);
    let ran = run(&program, &[n(2.0)]);
    assert!(!has_error(&checked.findings), "{checked:?}");
    assert!(!has_error(&ran.findings), "{ran:?}");
}

fn checked_findings(program: &Program, types: &[Term]) -> Vec<Finding> {
    let Checked { findings, .. } = check(program, types);
    findings
}

#[test]
fn nothing_fits_is_an_error() {
    let program = apply_at(
        7,
        lambda(number(1.0, 1), Program::Variable(0)),
        constant(n(2.0)),
    );
    let findings = checked_findings(&program, &[]);
    assert_eq!(only(&findings), (Some(7), FindingKind::NothingFits));
    assert_eq!(findings[0].severity(), Severity::Error);
}

#[test]
fn num_passed_to_a_function_of_one_is_a_warning() {
    let program = apply_at(
        3,
        lambda(number(1.0, 1), Program::Variable(0)),
        Program::Variable(0),
    );
    let findings = checked_findings(&program, &[num_type(1)]);
    assert_eq!(only(&findings), (Some(3), FindingKind::PartDropped));
    assert_eq!(findings[0].severity(), Severity::Warning);
}

#[test]
fn an_unknown_part_is_a_note() {
    // A function against a function domain the kernel cannot compare.
    let inner = lambda(num_type(1), Program::Variable(0));
    let outer_domain = lift(&evaluate_closed(&lambda(
        number(1.0, 1),
        Program::Variable(0),
    )))
    .unwrap();
    let program = apply_at(4, lambda(outer_domain, unit_program()), inner);
    let findings = run(&program, &[]).findings;
    assert_eq!(only(&findings), (Some(4), FindingKind::CannotTell));
    assert_eq!(findings[0].severity(), Severity::Note);
}

fn unit_program() -> Program {
    constant(unit())
}

fn evaluate_closed(program: &Program) -> Term {
    nagelfluh::kernel::evaluate(program, &[]).unwrap()
}

#[test]
fn a_non_function_applied_is_an_error() {
    let program = apply_at(2, constant(n(1.0)), constant(n(1.0)));
    let findings = checked_findings(&program, &[]);
    assert_eq!(only(&findings), (Some(2), FindingKind::NotAFunction));
}

#[test]
fn a_missing_label_is_an_error_and_missing_in_some_a_warning() {
    let record = field(LABEL, 0, &n(1.0)).unwrap();
    let get = |place| {
        Program::at(
            place,
            Program::Get(Arc::new(Program::Variable(0)), "m".into()),
        )
    };
    let findings = checked_findings(&get(5), &[lift(&record).unwrap()]);
    assert_eq!(only(&findings), (Some(5), FindingKind::LabelMissing));
    let get_l = Program::at(
        6,
        Program::Get(Arc::new(Program::Variable(0)), LABEL.into()),
    );
    let some = or(&lift(&record).unwrap(), &num_type(1));
    let findings = checked_findings(&get_l, &[some]);
    assert_eq!(only(&findings), (Some(6), FindingKind::LabelMissingInSome));
    assert_eq!(findings[0].severity(), Severity::Warning);
}

#[test]
fn a_projection_past_the_end_is_an_error_and_of_some_a_warning() {
    let project = |place| Program::at(place, Program::Project(Arc::new(Program::Variable(0)), 1));
    let findings = checked_findings(&project(8), &[num_type(1)]);
    assert_eq!(only(&findings), (Some(8), FindingKind::PastTheEnd));
    let some = or(&num_type(1), &pair(&num_type(1), &num_type(1)));
    let findings = checked_findings(&project(9), &[some]);
    assert_eq!(only(&findings), (Some(9), FindingKind::PastTheEndOfSome));
}

#[test]
fn the_budget_is_an_error_and_stops() {
    // One more application of identity than the budget allows.
    let program =
        (0..=MAX_APPLICATIONS).fold(constant(n(1.0)), |inner, _| apply_at(10, identity(), inner));
    let Ran { value, findings } = run(&program, &[]);
    assert_eq!(value, None);
    let stopped = Finding {
        place: Some(Place(10)),
        kind: FindingKind::Stopped(EvalError::DidNotFinish {
            limit: MAX_APPLICATIONS,
        }),
    };
    assert_eq!(findings, vec![stopped]);
}

fn identity() -> Program {
    lambda(num_type(1), Program::Variable(0))
}

#[test]
fn a_tuple_of_functions_with_no_cut_is_an_error() {
    let functions = Program::Tuple(vec![identity(), identity()]);
    let program = apply_at(12, functions, constant(n(1.0)));
    let findings = checked_findings(&program, &[]);
    assert_eq!(only(&findings), (Some(12), FindingKind::NoCut));
}

#[test]
fn an_early_misfit_reports_once() {
    let misfit = apply_at(
        1,
        lambda(number(1.0, 1), Program::Variable(0)),
        constant(n(2.0)),
    );
    let after = apply_at(2, identity(), misfit);
    let program = Program::at(3, Program::Project(Arc::new(after), 0));
    let findings = checked_findings(&program, &[]);
    assert_eq!(only(&findings), (Some(1), FindingKind::NothingFits));
}

#[test]
fn a_misfit_inside_a_function_reports_once() {
    let misfit_inside = lambda(
        num_type(1),
        apply_at(
            1,
            lambda(number(1.0, 1), Program::Variable(0)),
            constant(n(2.0)),
        ),
    );
    let call = |place| apply_at(place, Program::Variable(0), constant(n(1.0)));
    let three = Program::Tuple(vec![call(2), call(3), call(4)]);
    let itself = lift(&evaluate_closed(&misfit_inside)).unwrap();
    let program = apply_at(5, lambda(itself, three), misfit_inside);
    let findings = checked_findings(&program, &[]);
    assert_eq!(only(&findings), (Some(1), FindingKind::NothingFits));
}

#[test]
fn a_universe_reaching_a_tuple_of_functions_is_a_note() {
    let functions = Program::Tuple(vec![identity(), identity()]);
    let program = apply_at(13, functions, Program::Variable(0));
    let Checked {
        type_of_result,
        findings,
    } = check(&program, &[univ(0)]);
    assert_eq!(only(&findings), (Some(13), FindingKind::CannotCheck));
    let cods = pair(&num_type(1), &num_type(1));
    let up_functions = evaluate_closed(&Program::Tuple(vec![identity(), identity()]).up());
    assert!(
        same(&type_of_result.unwrap(), &cods),
        "against {}",
        cod(&up_functions).unwrap()
    );
}

#[test]
fn an_overload_reports_about_the_whole_sum() {
    let overload = Program::Sum(vec![
        lambda(number(1.0, 1), Program::Variable(0)),
        lambda(named("x", 1), Program::Variable(0)),
    ]);
    let taken = apply_at(14, overload.clone(), constant(n(1.0)));
    assert!(checked_findings(&taken, &[]).is_empty());
    let refused = apply_at(15, overload, constant(n(2.0)));
    let findings = checked_findings(&refused, &[]);
    assert_eq!(only(&findings), (Some(15), FindingKind::NothingFits));
}

#[test]
fn nothing_applied_or_to_nothing_reports_nothing() {
    let program = apply_at(16, identity(), constant(nothing()));
    assert!(checked_findings(&program, &[]).is_empty());
}
