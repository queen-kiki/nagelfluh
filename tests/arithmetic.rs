//! The arithmetic builtins: every core operator and math intrinsic on known values against its
//! own computation, widths and repetition, wrong widths and wrong kinds of argument; and the
//! properties of one definition with two behaviours: on types it gives the lift of what it gives
//! on values, and the checked type of a program with arithmetic holds the lift of every run.

use std::sync::Arc;

use nagelfluh::{
    kernel::{
        Builtin, FindingKind, Primitive, Program, Term, apply, boxed, check, field, lift, named,
        num_type, number, run, text, text_type, tuple, within,
    },
    modules::arithmetic,
    native::Member,
    parse::{Environment, Supply, core_environment, evaluate_parsed, parse_term, print},
};
use proptest::prelude::*;

mod support;

use support::generate::{Generator, LABEL, Seed, n, pair};

/// Arguments every operation is tried on: inside the domain of `asin`, `sqrt` and `log`.
const SAMPLES: [f64; 3] = [0.25, 0.5, 0.75];
/// Generated programs the check property is tried on.
const CASES: u32 = 1024;
/// Nesting of generated programs.
const DEPTH: u32 = 3;
/// Givens of a generated program.
const GIVENS: usize = 2;

/// The core and the math intrinsics, each by its name.
fn full_environment() -> Environment {
    let mut environment = core_environment();
    for (name, primitive) in intrinsics() {
        environment.insert(name, nagelfluh::kernel::builtin(primitive));
    }
    environment
}

/// The primitives of the math intrinsics by name.
fn intrinsics() -> Vec<(String, Arc<dyn Primitive>)> {
    let members = arithmetic::math_module().members.into_iter();
    members
        .filter_map(|(name, member)| match member {
            Member::Builtin(primitive) => Some((name, primitive)),
            Member::Definition(_) => None,
        })
        .collect()
}

/// The primitives of the core operators and of the math intrinsics.
fn primitives() -> Vec<Arc<dyn Primitive>> {
    let operators = arithmetic::operators().into_iter();
    let operators = operators.map(|(_, term)| term.get::<Builtin>().unwrap().0.primitive.clone());
    let intrinsics = intrinsics().into_iter().map(|(_, primitive)| primitive);
    operators.chain(intrinsics).collect()
}

fn builtin(name: &str) -> Term {
    full_environment()[name].clone()
}

/// The value of `source`, printed, and the findings' kinds.
fn evaluated(source: &str) -> (String, Vec<FindingKind>) {
    let parsed = parse_term(source, &full_environment()).unwrap();
    let ran = evaluate_parsed(&parsed, Supply::Values(&[])).unwrap();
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

/// Each core operator and math intrinsic, applied in source to `SAMPLES` (one per argument
/// where it takes single numbers, else the vector of all three), gives what its primitive
/// computes.
#[test]
fn every_operation_on_known_values_is_its_computation() {
    for primitive in primitives() {
        let scalars: Vec<Vec<f64>> = (0..primitive.arity()).map(|i| vec![SAMPLES[i]]).collect();
        let vectors = vec![SAMPLES.to_vec(); primitive.arity()];
        let (arguments, want) = match primitive.compute(&scalars) {
            Ok(result) => (scalars, result),
            Err(_) => (vectors.clone(), primitive.compute(&vectors).unwrap()),
        };
        let written: Vec<String> = arguments.iter().map(|a| numbers(a)).collect();
        let source = format!("{} {}", primitive.name(), written.join(" "));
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

/// A base type on level 1 and a value of it.
fn base(seed: &mut Seed) -> (Term, Term) {
    match seed.below(3) {
        0 => (num_type(1), n(1.0)),
        1 => (num_type(1), n(2.0)),
        _ => (text_type(1), text("a", 0)),
    }
}

/// The type of a given and a value of it: a base type, a tuple or a box of base types, a record
/// of a base type, a singleton type.
fn given(seed: &mut Seed) -> (Term, Term) {
    match seed.below(5) {
        0 => base(seed),
        1 => {
            let ((a, x), (b, y)) = (base(seed), base(seed));
            (pair(&a, &b), pair(&x, &y))
        }
        2 => {
            let (t, v) = base(seed);
            (field(LABEL, 1, &t).unwrap(), field(LABEL, 0, &v).unwrap())
        }
        3 => match seed.below(2) {
            0 => (number(1.0, 1), n(1.0)),
            _ => (named("x", 1), named("x", 0)),
        },
        _ => {
            let ((a, x), (b, y)) = (base(seed), base(seed));
            (boxed(&pair(&a, &b)).unwrap(), boxed(&pair(&x, &y)).unwrap())
        }
    }
}

/// A generated program applying `generated_builtins`, the types of its givens and values of them.
fn case(seed: u64) -> (Program, Vec<Term>, Vec<Term>) {
    let mut generator = Generator::with_builtins(seed, generated_builtins());
    let program = generator.program(GIVENS, DEPTH);
    let (types, values) = (0..GIVENS).map(|_| given(&mut generator.seed)).unzip();
    (program, types, values)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(CASES))]

    #[test]
    fn the_checked_type_with_arithmetic_holds_the_lift_of_every_run(seed in any::<u64>()) {
        let (program, types, values) = case(seed);
        let checked = check(&program, &types);
        let ran = run(&program, &values);
        if let (Some(t), Some(value)) = (checked.type_of_result, ran.value) {
            let lifted = lift(&value).unwrap();
            prop_assert!(within(&lifted, &t), "{}: {} not within {}", program, lifted, t);
        }
    }
}

#[test]
fn a_check_of_arithmetic_on_a_given_is_num() {
    let program = Program::apply(Program::Constant(builtin("neg")), Program::Variable(0));
    let checked = check(&program, &[num_type(1)]);
    assert_eq!(checked.type_of_result, Some(num_type(1)));
    assert!(checked.findings.is_empty());
}
