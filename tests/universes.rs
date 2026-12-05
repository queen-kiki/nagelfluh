//! Universes (SPEC section 7) and the laws of `within` with universes in the terms, against the
//! set model (`support`). A universe is a pattern letter there: the model's `within_patterns`
//! replaces each universe on the narrower side by runs of a name no test writes, and matches
//! each resulting word against the wider side by trying every division. Projection and label
//! lookup are left out of the generator: they are not defined on universes yet.

use nagelfluh::kernel::{
    AlgebraError, Former, Term, boxed, field, get, lift, named, nothing, num_type, number, of_type,
    project, same, sum, tuple, unit, univ, within,
};
use proptest::prelude::*;

mod support;

use support::{Lang, Letter, up};

#[derive(Clone, Copy, Debug)]
enum Atom {
    Name(&'static str, u32),
    Number(f64, u32),
    NumType(u32),
    Univ(u32),
}

const POOL: [Atom; 10] = [
    Atom::Name("x", 0),
    Atom::Name("x", 1),
    Atom::Name("y", 1),
    Atom::Name("y", 2),
    Atom::Number(1.0, 0),
    Atom::Number(1.0, 1),
    Atom::NumType(1),
    Atom::NumType(2),
    Atom::Univ(0),
    Atom::Univ(1),
];
const LABELS: [(&str, u32); 2] = [("l", 0), ("l", 1)];
const NUMBERS: [f64; 2] = [1.0, 7.5];
const TEXTS: [&str; 1] = ["unwritten"];
/// Universe indices the properties check against.
const INDICES: u32 = 3;
const DEPTH: u32 = 3;

fn atom(a: Atom) -> Term {
    match a {
        Atom::Name(n, level) => named(n, level),
        Atom::Number(v, level) => number(v, level),
        Atom::NumType(level) => num_type(level),
        Atom::Univ(index) => univ(index),
    }
}

fn letters_of(a: Atom) -> Vec<Letter> {
    match a {
        Atom::Name(n, level) => vec![Letter::Name(n.into(), level)],
        Atom::Number(v, level) => vec![Letter::Number(v.to_bits(), level)],
        Atom::NumType(level) => NUMBERS
            .iter()
            .map(|v| Letter::Number(v.to_bits(), level))
            .collect(),
        Atom::Univ(index) => vec![Letter::Univ(index)],
    }
}

fn read(term: &Term) -> Lang<Letter> {
    support::read::read(
        term,
        &support::read::Values {
            numbers: &NUMBERS,
            texts: &TEXTS,
        },
    )
}

#[derive(Clone, Debug)]
enum Expr {
    Atom(Atom),
    Unit,
    Zero,
    Tup(Box<Expr>, Box<Expr>),
    Sum(Box<Expr>, Box<Expr>),
    Lift(Box<Expr>),
    Box(Box<Expr>),
    Field(usize, Box<Expr>),
}

fn expr() -> impl Strategy<Value = Expr> {
    let leaf = prop_oneof![
        6 => (0..POOL.len()).prop_map(|i| Expr::Atom(POOL[i])),
        1 => Just(Expr::Unit),
        1 => Just(Expr::Zero),
    ];
    leaf.prop_recursive(DEPTH, 16, 2, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(|(a, b)| Expr::Tup(a.into(), b.into())),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| Expr::Sum(a.into(), b.into())),
            inner.clone().prop_map(|a| Expr::Lift(a.into())),
            inner.clone().prop_map(|a| Expr::Box(a.into())),
            (0..LABELS.len(), inner).prop_map(|(l, a)| Expr::Field(l, a.into())),
        ]
    })
}

fn tup(a: &Term, b: &Term) -> Term {
    tuple(&[a.clone(), b.clone()]).unwrap()
}

fn or(a: &Term, b: &Term) -> Term {
    sum(&[a.clone(), b.clone()]).unwrap()
}

fn up_term(a: &Term) -> Term {
    lift(a).unwrap()
}

fn has(e: &Term, t: &Term) -> bool {
    of_type(e, t).unwrap()
}

fn kernel(e: &Expr) -> Term {
    match e {
        Expr::Atom(a) => atom(*a),
        Expr::Unit => unit(),
        Expr::Zero => nothing(),
        Expr::Tup(a, b) => tup(&kernel(a), &kernel(b)),
        Expr::Sum(a, b) => or(&kernel(a), &kernel(b)),
        Expr::Lift(a) => up_term(&kernel(a)),
        Expr::Box(a) => boxed(&kernel(a)).unwrap(),
        Expr::Field(l, a) => field(LABELS[*l].0, LABELS[*l].1, &kernel(a)).unwrap(),
    }
}

fn meaning(e: &Expr) -> Lang<Letter> {
    match e {
        Expr::Atom(a) => support::letters(&letters_of(*a)),
        Expr::Unit => support::one(),
        Expr::Zero => support::zero(),
        Expr::Tup(a, b) => support::tup(&meaning(a), &meaning(b)),
        Expr::Sum(a, b) => support::sum(&meaning(a), &meaning(b)),
        Expr::Lift(a) => support::lift(&meaning(a), up),
        Expr::Box(a) => support::boxed(&meaning(a)),
        Expr::Field(l, a) => {
            let (name, level) = LABELS[*l];
            let name = support::letters(&[Letter::Name(name.into(), level)]);
            support::boxed(&support::tup(&name, &meaning(a)))
        }
    }
}

/// Terms on level 0 only: values built from the level-0 atoms of the pool and labels on level 0.
fn value() -> impl Strategy<Value = Expr> {
    let leaf = prop_oneof![
        Just(Expr::Atom(Atom::Name("x", 0))),
        Just(Expr::Atom(Atom::Number(1.0, 0))),
        Just(Expr::Unit),
        Just(Expr::Zero),
    ];
    leaf.prop_recursive(DEPTH, 16, 2, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(|(a, b)| Expr::Tup(a.into(), b.into())),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| Expr::Sum(a.into(), b.into())),
            inner.clone().prop_map(|a| Expr::Box(a.into())),
            inner.prop_map(|a| Expr::Field(0, a.into())),
        ]
    })
}

/// A term on level `n`: a value lifted `n` times. Labels are lifted with it.
fn on_level(e: &Expr, n: u32) -> Term {
    (0..n).fold(kernel(e), |t, _| up_term(&t))
}

fn pair() -> impl Strategy<Value = (Expr, Expr)> {
    (expr(), expr())
}

fn terms3() -> impl Strategy<Value = (Expr, Expr, Expr)> {
    (expr(), expr(), expr())
}

fn model_same(a: &Lang<Letter>, b: &Lang<Letter>) -> bool {
    support::within_patterns(a, b) && support::within_patterns(b, a)
}

proptest! {
    #[test]
    fn alternatives_are_the_meaning(e in expr()) {
        prop_assert!(model_same(&read(&kernel(&e)), &meaning(&e)));
    }

    #[test]
    fn within_agrees_with_model((a, b) in pair()) {
        let expected = support::within_patterns(&meaning(&a), &meaning(&b));
        prop_assert_eq!(within(&kernel(&a), &kernel(&b)), expected);
    }

    #[test]
    fn rule_7_1_universe_is_level_check(e in expr(), n in 0..INDICES) {
        let expected = support::all_on_level(&meaning(&e), n);
        prop_assert_eq!(has(&kernel(&e), &univ(n)), expected);
    }

    #[test]
    fn rule_7_2_name_in_its_universe(n in 0..INDICES) {
        prop_assert!(has(&named("x", n), &univ(n)));
    }

    /// `P@n` of the SPEC is `num_type(n + 1)`.
    #[test]
    fn rule_7_3_base_type_in_universe(n in 0..INDICES) {
        prop_assert!(within(&num_type(n + 1), &univ(n)));
        prop_assert!(has(&num_type(n + 1), &univ(n + 1)));
    }

    #[test]
    fn rule_7_4_universe_in_next(n in 0..INDICES) {
        prop_assert!(has(&univ(n), &univ(n + 1)));
    }

    #[test]
    fn rule_7_5_universe_not_in_itself(n in 0..INDICES) {
        prop_assert!(!has(&univ(n), &univ(n)));
    }

    #[test]
    fn rule_7_6_unit_in_every_universe(n in 0..INDICES) {
        prop_assert!(has(&unit(), &univ(n)));
    }

    /// Given `a :: Univ n` and `b :: Univ n` (made to hold: both on level n).
    #[test]
    fn rule_7_7_tuple_in_universe((a, b) in (value(), value()), n in 0..INDICES) {
        let (a, b) = (on_level(&a, n), on_level(&b, n));
        prop_assert!(has(&a, &univ(n)) && has(&b, &univ(n)));
        prop_assert!(has(&tup(&a, &b), &univ(n)));
    }

    /// Given `e :: Univ n` (made to hold).
    #[test]
    fn rule_7_8_box_in_universe(e in value(), n in 0..INDICES) {
        let e = on_level(&e, n);
        prop_assert!(has(&e, &univ(n)));
        prop_assert!(has(&boxed(&e).unwrap(), &univ(n)));
    }

    /// Given `e :: Univ n` (made to hold).
    #[test]
    fn rule_7_9_field_in_universe(e in value(), n in 0..INDICES) {
        let e = on_level(&e, n);
        prop_assert!(has(&e, &univ(n)));
        prop_assert!(has(&field("l", n, &e).unwrap(), &univ(n)));
    }

    #[test]
    fn rule_3_2_reflexive_with_universes(a in expr()) {
        let a = kernel(&a);
        prop_assert!(within(&a, &a));
    }

    #[test]
    fn rule_3_3_transitive_with_universes((a, b, c) in terms3()) {
        let (a, b, c) = (kernel(&a), kernel(&b), kernel(&c));
        let b = or(&a, &b);
        let c = or(&b, &c);
        prop_assert!(within(&a, &b) && within(&b, &c) && within(&a, &c));
    }

    #[test]
    fn rule_3_7_least_upper_bound_with_universes((a, b, c) in terms3()) {
        let (a, b, c) = (kernel(&a), kernel(&b), kernel(&c));
        prop_assert_eq!(within(&or(&a, &b), &c), within(&a, &c) && within(&b, &c));
    }

    /// Given `a within A` and `b within B` (made to hold by widening).
    #[test]
    fn rule_3_8_tuple_monotone_with_universes((a, b) in pair(), (x, y) in pair()) {
        let (a, b, x, y) = (kernel(&a), kernel(&b), kernel(&x), kernel(&y));
        let (big_a, big_b) = (or(&a, &x), or(&b, &y));
        prop_assert!(within(&tup(&a, &b), &tup(&big_a, &big_b)));
    }

    #[test]
    fn rule_3_9_sum_monotone_with_universes((a, b) in pair(), (x, y) in pair()) {
        let (a, b, x, y) = (kernel(&a), kernel(&b), kernel(&x), kernel(&y));
        let (big_a, big_b) = (or(&a, &x), or(&b, &y));
        prop_assert!(within(&or(&a, &b), &or(&big_a, &big_b)));
    }
}

#[test]
fn value_in_universe_zero() {
    assert!(has(&named("x", 0), &univ(0)));
    assert!(has(&number(1.0, 0), &univ(0)));
    assert!(!has(&named("x", 1), &univ(0)));
}

#[test]
fn num_in_universe_one_and_within_zero() {
    assert!(has(&num_type(1), &univ(1)));
    assert!(within(&num_type(1), &univ(0)));
}

#[test]
fn universe_in_next_not_itself() {
    assert!(has(&univ(0), &univ(1)));
    assert!(!has(&univ(0), &univ(0)));
}

#[test]
fn unit_in_universes() {
    for n in 0..4 {
        assert!(has(&unit(), &univ(n)));
    }
}

#[test]
fn tuple_and_record_of_values_in_universe_zero() {
    let pair = tup(&named("x", 0), &number(1.0, 0));
    assert!(has(&pair, &univ(0)));
    let record = tup(
        &field("a", 0, &named("x", 0)).unwrap(),
        &field("b", 0, &number(2.0, 0)).unwrap(),
    );
    assert!(has(&record, &univ(0)));
}

#[test]
fn mixed_levels_in_no_universe() {
    let mixed = tup(&named("x", 0), &named("y", 1));
    for n in 0..4 {
        assert!(!has(&mixed, &univ(n)));
    }
}

#[test]
fn universe_covers_runs() {
    let wider = tup(&univ(0), &named("x", 1));
    let three = tuple(&[named("x", 1), named("y", 1), named("x", 1)]).unwrap();
    let two = tup(&named("x", 1), &named("y", 1));
    let model = |t: &Term| read(t);
    assert_eq!(
        within(&three, &wider),
        support::within_patterns(&model(&three), &model(&wider))
    );
    assert_eq!(
        within(&two, &wider),
        support::within_patterns(&model(&two), &model(&wider))
    );
    assert!(within(&three, &wider));
    assert!(!within(&two, &wider));
}

#[test]
fn two_universes_within_one() {
    assert!(within(&tup(&univ(0), &univ(0)), &univ(0)));
    assert!(within(&univ(0), &univ(0)));
}

#[test]
fn value_beside_universe_is_absorbed() {
    assert!(same(&or(&named("x", 1), &univ(0)), &univ(0)));
    assert_eq!(or(&named("x", 1), &univ(0)).to_string(), "Atom@1*");
    assert_eq!(or(&univ(0), &named("x", 1)).to_string(), "Atom@1*");
    assert_eq!(up_term(&univ(0)).to_string(), "Atom@2*");
}

#[test]
fn projection_meeting_a_universe_is_an_error() {
    let term = tup(&named("x", 1), &univ(0));
    assert_eq!(project(&term, 0).unwrap(), named("x", 1));
    assert_eq!(
        project(&term, 1),
        Err(AlgebraError::MeetsUniverse {
            at: Former::Project { part: 0 }
        })
    );
}

#[test]
fn label_lookup_meeting_a_universe_is_an_error() {
    let record = field("l", 0, &named("x", 0)).unwrap();
    assert_eq!(get(&record, "l").unwrap(), named("x", 0));
    let hidden = boxed(&tup(&univ(0), &named("x", 1))).unwrap();
    for term in [tup(&record, &univ(0)), hidden] {
        assert_eq!(
            get(&term, "l"),
            Err(AlgebraError::MeetsUniverse {
                at: Former::Get { part: 0 }
            })
        );
    }
}
