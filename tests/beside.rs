//! Tuples of functions applied side by side (SPEC [9.17] to [9.20], [9.23]) against the brute
//! force reference (`support/beside.rs`), and fixed cases. Over 300 lines: one table of small
//! functions, built both in the kernel and in the reference, serves every property.

use std::sync::Arc;

use nagelfluh::kernel::{
    EvalError, MAX_SIDE_BY_SIDE, Program, Term, apply, cod, dom, evaluate, lift, nothing, num_type,
    number, part, same, sum, tuple, unit, univ, within,
};
use proptest::{prelude::*, test_runner::TestCaseError};

mod support;

use support::{
    Lang, Letter,
    beside::{beside, function_value},
    outcome,
    program::{Function, Prog, Program as Reference},
};

/// What a base type stands for when read: every literal written, and 9, never written.
const NUMBERS: [f64; 4] = [1.0, 2.0, 3.0, 9.0];
/// The literals arguments are made of.
const LITERALS: [f64; 3] = [1.0, 2.0, 3.0];

/// An atom of a value or a domain: a literal or `Num`, on the level of the term it is in.
#[derive(Clone, Copy, Debug)]
enum Value {
    Literal(f64),
    Num,
}

type Words = Vec<Vec<Value>>;

#[derive(Clone, Copy, Debug)]
enum Body {
    Identity,
    Constant(f64),
    PairWithItself,
    First,
    /// `x, 3`.
    Tagged,
}

/// A function: a sum of lambdas, each a domain one level up and a body.
type Fun = Vec<(Words, Body)>;

fn num_domain() -> Words {
    vec![vec![Value::Num]]
}

/// The table the generator picks from: identity, a constant, pair-with-itself, a projection,
/// a domain of two lengths, an overload, and identity on two literals.
fn table() -> Vec<Fun> {
    use Value::*;
    vec![
        vec![(num_domain(), Body::Identity)],
        vec![(num_domain(), Body::Constant(3.0))],
        vec![(num_domain(), Body::PairWithItself)],
        vec![(vec![vec![Num, Num]], Body::First)],
        vec![(vec![vec![], vec![Num]], Body::Tagged)],
        vec![
            (vec![vec![Literal(1.0)]], Body::Identity),
            (vec![vec![Literal(2.0)]], Body::Constant(3.0)),
        ],
        vec![(vec![vec![Literal(1.0)], vec![Literal(2.0)]], Body::Identity)],
    ]
}

/// Functions with one length of domain, all of whose arguments fit `Num`s of that length.
const ONE_LENGTH: [usize; 4] = [0, 1, 2, 3];

fn kernel_atom(v: Value, level: u32) -> Term {
    match v {
        Value::Literal(x) => number(x, level),
        Value::Num => num_type(level),
    }
}

fn term(words: &Words, level: u32) -> Term {
    let alternatives: Vec<Term> = words
        .iter()
        .map(|w| {
            let atoms: Vec<Term> = w.iter().map(|&v| kernel_atom(v, level)).collect();
            tuple(&atoms).unwrap()
        })
        .collect();
    sum(&alternatives).unwrap()
}

fn letters(v: Value, level: u32) -> Lang<Letter> {
    match v {
        Value::Literal(x) => support::letters(&[Letter::Number(x.to_bits(), level)]),
        Value::Num => {
            let all: Vec<Letter> = NUMBERS
                .iter()
                .map(|x| Letter::Number(x.to_bits(), level))
                .collect();
            support::letters(&all)
        }
    }
}

fn lang(words: &Words, level: u32) -> Lang<Letter> {
    words.iter().fold(support::zero(), |all, w| {
        let word = w
            .iter()
            .fold(support::one(), |t, &v| support::tup(&t, &letters(v, level)));
        support::sum(&all, &word)
    })
}

fn kernel_body(body: Body) -> Program {
    let x = || Program::Variable(0);
    match body {
        Body::Identity => x(),
        Body::Constant(c) => Program::Constant(number(c, 0)),
        Body::PairWithItself => Program::Tuple(vec![x(), x()]),
        Body::First => Program::Project(Arc::new(x()), 0),
        Body::Tagged => Program::Tuple(vec![x(), Program::Constant(number(3.0, 0))]),
    }
}

fn reference_body(body: Body) -> Reference {
    let x = || Box::new(Prog::Var(0));
    let three = || Box::new(Prog::Const(letters(Value::Literal(3.0), 0)));
    match body {
        Body::Identity => Prog::Var(0),
        Body::Constant(c) => Prog::Const(letters(Value::Literal(c), 0)),
        Body::PairWithItself => Prog::Tup(x(), x()),
        Body::First => Prog::Proj(0, x()),
        Body::Tagged => Prog::Tup(x(), three()),
    }
}

fn kernel_function(f: &Fun) -> Term {
    let lambdas: Vec<Program> = f
        .iter()
        .map(|(d, b)| Program::lambda(Program::Constant(term(d, 1)), kernel_body(*b)))
        .collect();
    evaluate(&Program::Sum(lambdas), &[]).unwrap()
}

fn reference_function(f: &Fun) -> Lang<Letter> {
    f.iter().fold(support::zero(), |all, (d, b)| {
        let one = function_value(Function {
            domain: lang(d, 1),
            body: reference_body(*b),
            env: Vec::new(),
            arguments: None,
        });
        support::sum(&all, &one)
    })
}

fn row(functions: &[Fun]) -> Term {
    let terms: Vec<Term> = functions.iter().map(kernel_function).collect();
    tuple(&terms).unwrap()
}

fn read(t: &Term) -> Lang<Letter> {
    let values = support::read::Values {
        numbers: &NUMBERS,
        texts: &[],
    };
    support::read::read(t, &values)
}

fn or(a: &Term, b: &Term) -> Term {
    sum(&[a.clone(), b.clone()]).unwrap()
}

fn pair(a: &Term, b: &Term) -> Term {
    tuple(&[a.clone(), b.clone()]).unwrap()
}

fn n(x: f64) -> Term {
    number(x, 0)
}

fn value() -> impl Strategy<Value = Value> {
    prop_oneof![
        3 => prop::sample::select(LITERALS.to_vec()).prop_map(Value::Literal),
        1 => Just(Value::Num),
    ]
}

/// Small sums of tuples of length 0 to 3.
fn argument() -> impl Strategy<Value = Words> {
    prop::collection::vec(prop::collection::vec(value(), 0..=3), 1..=3)
}

fn function() -> impl Strategy<Value = Fun> {
    prop::sample::select(table())
}

fn one_length_function() -> impl Strategy<Value = Fun> {
    prop::sample::select(ONE_LENGTH.to_vec()).prop_map(|i| table()[i].clone())
}

/// The length of the one-length domain of a function of `ONE_LENGTH`.
fn domain_length(f: &Fun) -> usize {
    f[0].0[0].len()
}

/// Words of `length` `Num`s or literals, all fitting `Num, .., Num`.
fn fitting(length: usize) -> impl Strategy<Value = Words> {
    prop::collection::vec(prop::collection::vec(value(), length..=length), 1..=2)
}

proptest! {
    #[test]
    fn kernel_equals_reference_9_17(fs in prop::collection::vec(function(), 2..=3), x in argument()) {
        let kernel = outcome(apply(&row(&fs), &term(&x, 0)))?;
        let reference_functions: Vec<_> = fs.iter().map(reference_function).collect();
        let expected = beside(&reference_functions, &read(&term(&x, 0)));
        prop_assert_eq!(read(&kernel), expected, "kernel {}", kernel);
    }

    #[test]
    fn parts_that_fit_go_to_each_function_9_18(
        (f, a) in one_length_function().prop_flat_map(|f| { let l = domain_length(&f); (Just(f), fitting(l)) }),
        (g, b) in one_length_function().prop_flat_map(|g| { let l = domain_length(&g); (Just(g), fitting(l)) }),
    ) {
        let (a, b) = (term(&a, 0), term(&b, 0));
        let (kf, kg) = (kernel_function(&f), kernel_function(&g));
        let together = outcome(apply(&pair(&kf, &kg), &pair(&a, &b)))?;
        let apart = pair(&outcome(apply(&kf, &a))?, &outcome(apply(&kg, &b))?);
        prop_assert!(same(&together, &apart), "{} against {}", together, apart);
    }

    #[test]
    fn one_tuple_is_cut_every_way_9_19(f in function(), g in function(), w in prop::collection::vec(value(), 0..=3)) {
        let word = term(&vec![w.clone()], 0);
        let (kf, kg) = (kernel_function(&f), kernel_function(&g));
        let together = outcome(apply(&pair(&kf, &kg), &word))?;
        let splits: Vec<Term> = (0..=w.len())
            .map(|i| {
                let head = term(&vec![w[..i].to_vec()], 0);
                let tail = term(&vec![w[i..].to_vec()], 0);
                Ok(pair(&outcome(apply(&kf, &head))?, &outcome(apply(&kg, &tail))?))
            })
            .collect::<Result<_, TestCaseError>>()?;
        let expected = outcome(sum(&splits))?;
        prop_assert!(same(&together, &expected), "{} against {}", together, expected);
    }

    #[test]
    fn identities_give_the_part_that_can_be_cut_9_20(x in argument()) {
        let identity = &table()[0];
        let one_or_two = &table()[6];
        let (d, e) = (term(&identity[0].0, 1), term(&one_or_two[0].0, 1));
        let ids = pair(&kernel_function(identity), &kernel_function(one_or_two));
        let argument = term(&x, 0);
        let result = outcome(apply(&ids, &argument))?;
        let cuts: Vec<Term> = x
            .iter()
            .flat_map(|w| (0..=w.len()).map(move |i| (w[..i].to_vec(), w[i..].to_vec())))
            .map(|(u, v)| {
                let u = outcome(part(&term(&vec![u], 0), &d))?.term;
                let v = outcome(part(&term(&vec![v], 0), &e))?.term;
                Ok(pair(&u, &v))
            })
            .collect::<Result<_, TestCaseError>>()?;
        let expected = outcome(sum(&cuts))?;
        prop_assert!(same(&result, &expected), "{} against {}", result, expected);
        prop_assert!(within(&result, &argument));
    }

    #[test]
    fn one_function_in_a_tuple_is_the_function(f in function(), x in argument()) {
        let kf = kernel_function(&f);
        prop_assert_eq!(&outcome(tuple(std::slice::from_ref(&kf)))?, &kf);
        let argument = term(&x, 0);
        prop_assert_eq!(outcome(apply(&row(&[f]), &argument))?, outcome(apply(&kf, &argument))?);
    }

    #[test]
    fn three_functions_are_the_first_beside_the_rest(
        fs in prop::collection::vec(function(), 3..=3),
        x in argument(),
    ) {
        let kernel = outcome(apply(&row(&fs), &term(&x, 0)))?;
        let rf: Vec<_> = fs.iter().map(reference_function).collect();
        let argument = read(&term(&x, 0));
        prop_assert_eq!(read(&kernel), beside(&rf, &argument));
    }

    #[test]
    fn a_sum_of_rows_applies_row_by_row_9_6(
        fs in prop::collection::vec(function(), 2..=2),
        gs in prop::collection::vec(function(), 2..=2),
        x in argument(),
    ) {
        let (first, second) = (row(&fs), row(&gs));
        let argument = term(&x, 0);
        let together = outcome(apply(&or(&first, &second), &argument))?;
        let apart = or(&outcome(apply(&first, &argument))?, &outcome(apply(&second, &argument))?);
        prop_assert!(same(&together, &apart), "{} against {}", together, apart);
    }

    #[test]
    fn bigger_argument_bigger_result(fs in prop::collection::vec(function(), 2..=2), x in argument(), y in argument()) {
        let functions = row(&fs);
        let small = outcome(apply(&functions, &term(&x, 0)))?;
        let large = outcome(apply(&functions, &or(&term(&x, 0), &term(&y, 0))))?;
        prop_assert!(within(&small, &large), "{} not within {}", small, large);
    }

    #[test]
    fn lift_of_result_within_lifted_application(fs in prop::collection::vec(function(), 2..=2), x in argument()) {
        let functions = row(&fs);
        let argument = term(&x, 0);
        let lifted_result = outcome(lift(&outcome(apply(&functions, &argument))?))?;
        let on_lifted = outcome(apply(&outcome(lift(&functions))?, &outcome(lift(&argument))?))?;
        prop_assert!(within(&lifted_result, &on_lifted), "{} not within {}", lifted_result, on_lifted);
    }

    #[test]
    fn dom_and_cod_of_a_tuple_are_tuples_9_23(f in function(), g in function()) {
        let (kf, kg) = (kernel_function(&f), kernel_function(&g));
        let functions = pair(&kf, &kg);
        let doms = pair(&outcome(dom(&kf))?, &outcome(dom(&kg))?);
        let cods = pair(&outcome(cod(&kf))?, &outcome(cod(&kg))?);
        prop_assert!(same(&outcome(dom(&functions))?, &doms));
        prop_assert!(same(&outcome(cod(&functions))?, &cods));
    }
}

fn identity() -> Term {
    kernel_function(&table()[0])
}

#[test]
fn identities_keep_a_correlated_sum() {
    let x = or(&pair(&n(1.0), &n(2.0)), &pair(&n(3.0), &n(4.0)));
    let result = apply(&pair(&identity(), &identity()), &x).unwrap();
    assert!(same(&result, &x), "{result}");
    assert!(!within(&pair(&n(1.0), &n(4.0)), &result));
}

#[test]
fn two_cuts_give_both() {
    // `(1, 2, 3)` cut after two atoms or after one; `x, 3` beside itself on `1` cut before or
    // after it.
    let first = kernel_function(&table()[3]);
    let w = tuple(&[n(1.0), n(2.0), n(3.0)]).unwrap();
    let result = apply(&pair(&first, &identity()), &w).unwrap();
    assert!(same(&result, &pair(&n(1.0), &n(3.0))), "{result}");
    let result = apply(&pair(&identity(), &first), &w).unwrap();
    assert!(same(&result, &pair(&n(1.0), &n(2.0))), "{result}");
    let tagged = kernel_function(&table()[4]);
    let result = apply(&pair(&tagged, &tagged), &n(1.0)).unwrap();
    let expected = or(
        &tuple(&[n(3.0), n(1.0), n(3.0)]).unwrap(),
        &tuple(&[n(1.0), n(3.0), n(3.0)]).unwrap(),
    );
    assert!(same(&result, &expected), "{result}");
}

#[test]
fn no_cut_gives_nothing() {
    let result = apply(&pair(&identity(), &identity()), &n(1.0)).unwrap();
    assert_eq!(result, nothing());
}

#[test]
fn a_non_function_in_the_tuple_gives_nothing() {
    let result = apply(&pair(&identity(), &n(1.0)), &pair(&n(1.0), &n(2.0))).unwrap();
    assert_eq!(result, nothing());
}

#[test]
fn unit_in_function_position_stays() {
    assert_eq!(apply(&unit(), &unit()).unwrap(), unit());
}

#[test]
fn a_universe_in_the_argument_cannot_be_cut() {
    let x = or(&pair(&n(1.0), &n(2.0)), &pair(&n(1.0), &univ(0)));
    let error = apply(&pair(&identity(), &identity()), &x).unwrap_err();
    assert_eq!(error, EvalError::CannotCut { alternative: 1 });
}

#[test]
fn too_many_heads_is_an_error() {
    let words: Vec<Term> = (0..=MAX_SIDE_BY_SIDE)
        .map(|i| pair(&n(i as f64), &n(i as f64)))
        .collect();
    let error = apply(&pair(&identity(), &identity()), &sum(&words).unwrap()).unwrap_err();
    assert_eq!(
        error,
        EvalError::TooManyPieces {
            limit: MAX_SIDE_BY_SIDE
        }
    );
}

#[test]
fn pair_with_itself_on_a_correlated_argument_gives_matching_pairs() {
    let twice = kernel_function(&table()[2]);
    let x = or(&pair(&n(1.0), &n(2.0)), &pair(&n(3.0), &n(4.0)));
    let result = apply(&pair(&twice, &identity()), &x).unwrap();
    let expected = or(
        &tuple(&[n(1.0), n(1.0), n(2.0)]).unwrap(),
        &tuple(&[n(3.0), n(3.0), n(4.0)]).unwrap(),
    );
    assert!(same(&result, &expected), "{result}");
}

#[test]
fn a_head_both_types_stand_for_meets_every_tail() {
    // `(Num, 1, a) | (1, Num, b)`: the head `1, 1` goes with both tails, so pair-with-itself
    // on the tails gives `1, 2` together.
    let first = kernel_function(&table()[3]);
    let twice = kernel_function(&table()[2]);
    let x = or(
        &tuple(&[num_type(0), n(1.0), n(1.0)]).unwrap(),
        &tuple(&[n(1.0), num_type(0), n(2.0)]).unwrap(),
    );
    let result = apply(&pair(&first, &twice), &x).unwrap();
    assert!(
        within(&tuple(&[n(1.0), n(1.0), n(2.0)]).unwrap(), &result),
        "{result}"
    );
}
