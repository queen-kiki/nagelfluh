//! The arithmetic builtins: every operation of the module on known values against its CPU
//! function, widths and repetition, wrong widths and wrong kinds of argument; and the properties
//! of one definition with three behaviours: on types it gives the lift of what it gives on
//! values, staging holds with arithmetic in the programs, the checked type holds the lift of every
//! run, and a computed unknown made twice the same way is one atom.

use nagelfluh::{
    builtin::bridge,
    kernel::{
        Computed, FindingKind, Identities, Program, Term, alternatives, apply, check, lift,
        num_type, number, run, same, substitute, tuple, unknowns, within,
    },
    modules::arithmetic,
    parse::{Environment, Supply, core_environment, evaluate_parsed, parse_term, print},
};
use nagelfluh_module::{Kind, Value};
use proptest::prelude::*;

mod support;

use support::staging::case;

/// Arguments every operation is tried on: inside the domain of `asin`, `sqrt` and `log`.
const SAMPLES: [f64; 3] = [0.25, 0.5, 0.75];
/// Generated programs per staging property.
const CASES: u32 = 1024;

fn full_environment() -> Environment {
    let mut env = core_environment();
    env.extend(bridge(&arithmetic::math_module()).members);
    env
}

fn builtin(name: &str) -> Term {
    full_environment()[name].clone()
}

/// The value of `source` with givens as unknowns, printed, and the findings' kinds.
fn evaluated(source: &str) -> (String, Vec<FindingKind>) {
    let parsed = parse_term(source, &full_environment()).unwrap();
    let ran = evaluate_parsed(&parsed, Supply::Unknowns(&mut Identities::new())).unwrap();
    let kinds = ran.findings.iter().map(|f| f.kind.clone()).collect();
    (ran.value.map_or("stopped".into(), |v| print(&v)), kinds)
}

fn value_of(source: &str) -> String {
    evaluated(source).0
}

fn numbers(values: &[f64]) -> String {
    let parts: Vec<String> = values.iter().map(|x| format!("{x:?}")).collect();
    format!("({})", parts.join(", "))
}

/// Each operation of the module, applied in source to `SAMPLES` (one per argument where it takes
/// single numbers, else the vector of all three), gives what its frame realisation gives.
#[test]
fn every_operation_on_known_values_is_its_cpu_function() {
    for declaration in arithmetic::module().declarations {
        let Kind::Constant(constant) = declaration.kind else {
            panic!("{} is not a constant", declaration.name)
        };
        let frame = constant.realisations.frame.as_ref().unwrap();
        let scalars: Vec<Vec<f64>> = (0..constant.parameters.len())
            .map(|i| vec![SAMPLES[i]])
            .collect();
        let vectors = vec![SAMPLES.to_vec(); constant.parameters.len()];
        let numbers_of = |a: &[Vec<f64>]| a.iter().cloned().map(Value::Number).collect::<Vec<_>>();
        let (arguments, result) = match frame(&numbers_of(&scalars)) {
            Ok(result) => (scalars, result),
            Err(_) => (vectors.clone(), frame(&numbers_of(&vectors)).unwrap()),
        };
        let want = match result {
            Value::Number(result) => result,
            other => panic!("{other:?}"),
        };
        let written: Vec<String> = arguments.iter().map(|a| numbers(a)).collect();
        let source = format!("{} {}", declaration.name, written.join(" "));
        let want: Vec<Term> = want.into_iter().map(|x| number(x, 0)).collect();
        assert_eq!(value_of(&source), print(&tuple(&want).unwrap()), "{source}");
    }
}

#[test]
fn widths_and_repetition() {
    for (source, want) in [
        ("(1, 2, 3) * 2", "2, 4, 6"),
        ("2 * (1, 2, 3)", "2, 4, 6"),
        ("(1, 2) + (10, 20)", "11, 22"),
        ("min (max (-1, 0.5, 2) 0) 1", "0, 0.5, 1"),
        ("(0, 10) + ((10, 20) - (0, 10)) * 0.5", "5, 15"),
        ("dot (1, 2) (3, 4)", "11"),
        ("length (3, 4)", "5"),
        ("(0, 2) / length (0, 2)", "0, 1"),
        ("() + ()", "()"),
        ("add 1", "add 1"),
        ("(1 | 2) + 10", "11 | 12"),
    ] {
        assert_eq!(evaluated(source), (want.to_owned(), vec![]), "{source}");
    }
}

#[test]
fn wrong_widths_are_a_finding_and_nothing() {
    for (source, name, widths) in [
        ("(1, 2, 3) + (1, 2)", "add", vec![3, 2]),
        ("dot (1, 2) (1, 2, 3)", "dot", vec![2, 3]),
        ("length 1", "length", vec![1]),
    ] {
        let wrong = FindingKind::WrongWidths {
            name: name.into(),
            widths,
        };
        assert_eq!(evaluated(source), ("!".to_owned(), vec![wrong]), "{source}");
    }
}

#[test]
fn wrong_kinds_of_argument_do_not_fit() {
    for (source, want, finding) in [
        ("add \"a\" 1", "!", FindingKind::NothingFits),
        ("sin #x", "!", FindingKind::NothingFits),
        ("sin (1, \"a\")", "!", FindingKind::NothingFits),
        ("sin (0 | \"a\")", "0", FindingKind::PartDropped),
        ("add 1 (lift 1)", "!", FindingKind::MixedLevels),
    ] {
        assert_eq!(
            evaluated(source),
            (want.to_owned(), vec![finding]),
            "{source}"
        );
    }
}

#[test]
fn on_types_a_builtin_gives_the_type() {
    for (source, want) in [
        ("add Num Num", "Num"),
        ("add Num (lift 1)", "Num"),
        ("add Int Int", "Int"),
        ("mul Int Int", "Int"),
        ("add Int (lift 1)", "Int"),
        ("add Int Num", "Num"),
        ("div Int Int", "Num"),
        ("lift (1 + 2)", "3@1"),
        ("lift 1 + lift 2", "3@1"),
    ] {
        assert_eq!(evaluated(source), (want.to_owned(), vec![]), "{source}");
    }
}

/// Small numbers to try the builtins on.
fn small() -> impl Strategy<Value = f64> {
    (-8i32..8).prop_map(|k| f64::from(k) / 4.0)
}

fn applied(name: &str, arguments: &[Term]) -> Term {
    arguments
        .iter()
        .fold(builtin(name), |f, a| apply(&f, a).unwrap())
}

proptest! {
    #[test]
    fn an_operation_on_types_gives_the_lift_of_it_on_values(
        name in prop::sample::select(vec!["add", "sub", "mul", "div", "min", "atan2", "pow"]),
        a in prop::collection::vec(small(), 1..4),
        b in small(),
        widen_one in any::<bool>(),
    ) {
        let left = tuple(&a.iter().map(|&x| number(x, 0)).collect::<Vec<_>>()).unwrap();
        let right = number(b, 0);
        let on_values = applied(name, &[left.clone(), right.clone()]);
        let lifted = lift(&on_values).unwrap();
        let lifted_right = match widen_one {
            true => num_type(1),
            false => lift(&right).unwrap(),
        };
        let on_types = applied(name, &[lift(&left).unwrap(), lifted_right]);
        prop_assert!(within(&lifted, &on_types), "{lifted} not within {on_types}");
        if !widen_one {
            prop_assert_eq!(lifted, on_types);
        }
    }
}

/// Builtins the generated programs apply, with their arities.
fn generated_builtins() -> Vec<(Term, usize)> {
    [("add", 2), ("mul", 2), ("neg", 1), ("sin", 1), ("dot", 2)]
        .into_iter()
        .map(|(name, arity)| (builtin(name), arity))
        .collect()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(CASES))]

    #[test]
    fn staging_with_arithmetic_gives_the_run_on_values(seed in any::<u64>()) {
        let c = case(seed, &generated_builtins());
        let staged = run(&c.program, &c.unknowns);
        let ran = run(&c.program, &c.values);
        let (Some(staged_value), Some(value)) = (staged.value, ran.value) else {
            return Ok(());
        };
        let filled = substitute(&staged_value, &c.filling).unwrap();
        match staged.findings.is_empty() {
            true => prop_assert!(same(&filled, &value), "{}: {} staged, {} run", c.program, filled, value),
            false => prop_assert!(within(&value, &filled), "{}: {} not within {}", c.program, value, filled),
        }
    }

    #[test]
    fn the_checked_type_with_arithmetic_holds_the_lift_of_every_run(seed in any::<u64>()) {
        let c = case(seed, &generated_builtins());
        let checked = check(&c.program, &c.types);
        let ran = run(&c.program, &c.values);
        if let (Some(t), Some(value)) = (checked.type_of_result, ran.value) {
            let lifted = lift(&value).unwrap();
            prop_assert!(within(&lifted, &t), "{}: {} not within {}", c.program, lifted, t);
        }
    }
}

#[test]
fn a_computed_unknown_made_twice_the_same_way_is_one_atom() {
    let mut identities = Identities::new();
    let a = unknowns(&num_type(1), &mut identities).unwrap();
    let b = unknowns(&num_type(1), &mut identities).unwrap();
    let first = applied("add", &[a.clone(), b.clone()]);
    let second = applied("add", &[a.clone(), b.clone()]);
    assert!(first.get::<Computed>().is_some());
    assert_eq!(first, second);
    let both = tuple(&[first, second]).unwrap();
    assert_eq!(alternatives(&both)[0].len(), 2);
    let identity = |u: &Term| u.get::<nagelfluh::kernel::Unknown>().unwrap().0.identity;
    let filling = [
        (identity(&a), number(1.0, 0)),
        (identity(&b), number(2.0, 0)),
    ];
    let filled = substitute(&both, &filling).unwrap();
    let sum = applied("add", &[number(1.0, 0), number(2.0, 0)]);
    assert_eq!(filled, tuple(&[sum.clone(), sum]).unwrap());
}

#[test]
fn a_computed_unknown_lifts_to_its_type() {
    let u = unknowns(&num_type(1), &mut Identities::new()).unwrap();
    let staged = applied("sin", &[u]);
    assert_eq!(lift(&staged).unwrap(), num_type(1));
}

#[test]
fn a_check_of_arithmetic_on_a_given_is_num() {
    let program = Program::apply(Program::Constant(builtin("neg")), Program::Variable(0));
    let checked = check(&program, &[num_type(1)]);
    assert_eq!(checked.type_of_result, Some(num_type(1)));
    assert!(checked.findings.is_empty());
}

/// The staging property is not vacuous: some generated programs stage to a computed unknown
/// without a finding.
#[test]
fn generated_programs_reach_computed_unknowns() {
    let reached = (0..u64::from(CASES))
        .filter(|&seed| {
            let c = case(seed, &generated_builtins());
            let staged = run(&c.program, &c.unknowns);
            staged.findings.is_empty()
                && staged.value.is_some_and(|v| {
                    alternatives(&v)
                        .iter()
                        .flatten()
                        .any(|a| a.get::<Computed>().is_some())
                })
        })
        .count();
    assert!(reached > 10, "{reached}");
}

/// Squarings in the chains of `deep_equal_chains_compare_at_once`.
const CHAIN_DEPTH: usize = 64;
/// What "at once" means for comparing two such chains: a walk of the unshared tree would take
/// 2^64 steps.
const AT_ONCE: std::time::Duration = std::time::Duration::from_millis(100);

#[test]
fn deep_equal_chains_compare_at_once() {
    let u = unknowns(&num_type(1), &mut Identities::new()).unwrap();
    let chain = || (0..CHAIN_DEPTH).fold(u.clone(), |x, _| applied("mul", &[x.clone(), x]));
    let (first, second) = (chain(), chain());
    let started = std::time::Instant::now();
    assert_eq!(first, second);
    assert!(same(&first, &second));
    let both = nagelfluh::kernel::sum(&[first.clone(), second]).unwrap();
    assert_eq!(both, first);
    let other = applied("add", &[first.clone(), u]);
    assert_ne!(other, first);
    assert!(started.elapsed() < AT_ONCE, "{:?}", started.elapsed());
}
