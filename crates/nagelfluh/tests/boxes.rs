//! Boxes, labels, projection and label lookup (SPEC sections 6 and 8, rule [4.6]), against the
//! set model (`support`).

use nagelfluh::kernel::{
    Term, alternatives, boxed, field, get, lift, named, nothing, num_type, number, of_type,
    project, same, sum, text, tuple, unit, within,
};
use proptest::prelude::*;

mod support;

use support::{Lang, Letter, up};

#[derive(Clone, Copy, Debug)]
enum Atom {
    Name(&'static str, u32),
    Number(f64, u32),
    Text(&'static str, u32),
    NumType(u32),
}

const POOL: [Atom; 7] = [
    Atom::Name("x", 0),
    Atom::Name("x", 1),
    Atom::Name("l", 0),
    Atom::Number(1.0, 0),
    Atom::Number(2.0, 1),
    Atom::Text("a", 0),
    Atom::NumType(1),
];
/// Labels written by the generator, on two levels.
const LABELS: [(&str, u32); 3] = [("l", 0), ("l", 1), ("m", 0)];
/// Names looked up; `x` is never written as a label but may start a box.
const LOOKUPS: [&str; 3] = ["l", "m", "x"];
/// Positions projected.
const POSITIONS: usize = 3;
/// Values a base type stands for in the model, with one the pool never writes.
const NUMBERS: [f64; 3] = [1.0, 2.0, 7.5];
const TEXTS: [&str; 2] = ["a", "unwritten"];
const DEPTH: u32 = 4;

fn atom(a: Atom) -> Term {
    match a {
        Atom::Name(n, level) => named(n, level),
        Atom::Number(v, level) => number(v, level),
        Atom::Text(t, level) => text(t, level),
        Atom::NumType(level) => num_type(level),
    }
}

fn letters_of(a: Atom) -> Vec<Letter> {
    match a {
        Atom::Name(n, level) => vec![Letter::Name(n.into(), level)],
        Atom::Number(v, level) => vec![Letter::Number(v.to_bits(), level)],
        Atom::Text(t, level) => vec![Letter::Text(t.into(), level)],
        Atom::NumType(level) => NUMBERS
            .iter()
            .map(|v| Letter::Number(v.to_bits(), level))
            .collect(),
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
    Project(Box<Expr>, usize),
    Get(Box<Expr>, usize),
}

fn expr() -> impl Strategy<Value = Expr> {
    let leaf = prop_oneof![
        6 => (0..POOL.len()).prop_map(|i| Expr::Atom(POOL[i])),
        1 => Just(Expr::Unit),
        1 => Just(Expr::Zero),
    ];
    leaf.prop_recursive(DEPTH, 24, 2, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(|(a, b)| Expr::Tup(a.into(), b.into())),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| Expr::Sum(a.into(), b.into())),
            inner.clone().prop_map(|a| Expr::Lift(a.into())),
            inner.clone().prop_map(|a| Expr::Box(a.into())),
            (0..LABELS.len(), inner.clone()).prop_map(|(l, a)| Expr::Field(l, a.into())),
            (inner.clone(), 0..POSITIONS).prop_map(|(a, i)| Expr::Project(a.into(), i)),
            (inner, 0..LOOKUPS.len()).prop_map(|(a, l)| Expr::Get(a.into(), l)),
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

fn boxed_term(a: &Term) -> Term {
    boxed(a).unwrap()
}

fn label(name: &str, level: u32, e: &Term) -> Term {
    field(name, level, e).unwrap()
}

fn at(t: &Term, i: usize) -> Term {
    project(t, i).unwrap()
}

fn lookup(t: &Term, name: &str) -> Term {
    get(t, name).unwrap()
}

fn kernel(e: &Expr) -> Term {
    match e {
        Expr::Atom(a) => atom(*a),
        Expr::Unit => unit(),
        Expr::Zero => nothing(),
        Expr::Tup(a, b) => tup(&kernel(a), &kernel(b)),
        Expr::Sum(a, b) => or(&kernel(a), &kernel(b)),
        Expr::Lift(a) => up_term(&kernel(a)),
        Expr::Box(a) => boxed_term(&kernel(a)),
        Expr::Field(l, a) => label(LABELS[*l].0, LABELS[*l].1, &kernel(a)),
        Expr::Project(a, i) => at(&kernel(a), *i),
        Expr::Get(a, l) => lookup(&kernel(a), LOOKUPS[*l]),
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
        Expr::Project(a, i) => support::proj(*i, &meaning(a)),
        Expr::Get(a, l) => support::get(LOOKUPS[*l], &meaning(a)),
    }
}

fn pair() -> impl Strategy<Value = (Expr, Expr)> {
    (expr(), expr())
}

fn label_choice() -> impl Strategy<Value = (&'static str, u32)> {
    (0..LABELS.len()).prop_map(|l| LABELS[l])
}

fn is_empty(t: &Term) -> bool {
    alternatives(t).is_empty()
}

proptest! {
    #[test]
    fn alternatives_are_the_meaning(e in expr()) {
        prop_assert_eq!(read(&kernel(&e)), meaning(&e));
    }

    #[test]
    fn rule_4_6_lift_box(a in expr()) {
        let a = kernel(&a);
        prop_assert!(same(&up_term(&boxed_term(&a)), &boxed_term(&up_term(&a))));
    }

    #[test]
    fn rule_6_1_box_passes_sums((a, b) in pair()) {
        let (a, b) = (kernel(&a), kernel(&b));
        prop_assert!(same(&boxed_term(&or(&a, &b)), &or(&boxed_term(&a), &boxed_term(&b))));
    }

    #[test]
    fn rule_6_2_box_within((a, b) in pair()) {
        let expected = support::within(&meaning(&a), &meaning(&b));
        let (a, b) = (kernel(&a), kernel(&b));
        prop_assert_eq!(within(&boxed_term(&a), &boxed_term(&b)), expected);
        prop_assert_eq!(within(&a, &b), expected);
    }

    #[test]
    fn rule_6_3_box_typed((a, t) in pair()) {
        let (a, t) = (kernel(&a), kernel(&t));
        prop_assert_eq!(has(&boxed_term(&a), &boxed_term(&t)), has(&a, &t));
    }

    #[test]
    fn rule_6_4_label_passes_sums((a, b) in pair(), (name, level) in label_choice()) {
        let (a, b) = (kernel(&a), kernel(&b));
        prop_assert!(same(
            &label(name, level, &or(&a, &b)),
            &or(&label(name, level, &a), &label(name, level, &b)),
        ));
    }

    /// Given `e :: T` (made to hold by widening `T`).
    #[test]
    fn rule_6_5_label_typed((e, extra) in pair(), (name, level) in label_choice()) {
        let e = kernel(&e);
        let t = or(&up_term(&e), &kernel(&extra));
        prop_assert!(has(&e, &t));
        prop_assert!(has(&label(name, level, &e), &label(name, level + 1, &t)));
    }

    #[test]
    fn rule_8_1_projection_through_sums((a, b) in pair(), i in 0..POSITIONS) {
        let (a, b) = (kernel(&a), kernel(&b));
        prop_assert!(same(&at(&or(&a, &b), i), &or(&at(&a, i), &at(&b, i))));
        prop_assert!(same(&at(&nothing(), i), &nothing()));
        prop_assert!(same(&at(&unit(), i), &nothing()));
    }

    /// When `b` has a tuple; otherwise the tuple is `!` and so is its projection.
    #[test]
    fn rule_8_2_projection_head(b in expr(), x in 0..2usize) {
        let (x, b) = (atom(POOL[x]), kernel(&b));
        let head = at(&tup(&x, &b), 0);
        if is_empty(&b) {
            prop_assert!(same(&head, &nothing()));
        } else {
            prop_assert!(same(&head, &x));
        }
    }

    #[test]
    fn rule_8_3_projection_tail(b in expr(), x in 0..2usize, i in 0..POSITIONS) {
        let (x, b) = (atom(POOL[x]), kernel(&b));
        prop_assert!(same(&at(&tup(&x, &b), i + 1), &at(&b, i)));
    }

    #[test]
    fn rule_8_4_lift_projection(t in expr(), i in 0..POSITIONS) {
        let t = kernel(&t);
        prop_assert!(same(&up_term(&at(&t, i)), &at(&up_term(&t), i)));
    }

    /// Given `a within b` (made to hold).
    #[test]
    fn rule_8_5_projection_monotone((a, extra) in pair(), i in 0..POSITIONS) {
        let a = kernel(&a);
        let b = or(&a, &kernel(&extra));
        prop_assert!(within(&a, &b));
        prop_assert!(within(&at(&a, i), &at(&b, i)));
    }

    /// Given `t :: T` (made to hold).
    #[test]
    fn rule_8_6_projection_typed((t, extra) in pair(), i in 0..POSITIONS) {
        let t = kernel(&t);
        let big_t = or(&up_term(&t), &kernel(&extra));
        prop_assert!(has(&t, &big_t));
        prop_assert!(has(&at(&t, i), &at(&big_t, i)));
    }

    #[test]
    fn rule_8_7_lookup_through_sums((a, b) in pair(), l in 0..LOOKUPS.len()) {
        let (a, b, l) = (kernel(&a), kernel(&b), LOOKUPS[l]);
        prop_assert!(same(&lookup(&or(&a, &b), l), &or(&lookup(&a, l), &lookup(&b, l))));
    }

    #[test]
    fn rule_8_8_lookup_of_label(e in expr(), (name, level) in label_choice()) {
        let e = kernel(&e);
        prop_assert!(same(&lookup(&label(name, level, &e), name), &e));
    }

    /// When `a` and `b` each have a tuple: one that has none, `!`, is taken as `()`, since most
    /// generated terms with a projection or lookup are `!` and rejecting them exhausts proptest's
    /// rejects.
    #[test]
    fn rule_8_9_label_twice((a, b) in pair(), n in 0u32..2, m in 0u32..2) {
        let some_tuple = |t: Term| if is_empty(&t) { unit() } else { t };
        let (a, b) = (some_tuple(kernel(&a)), some_tuple(kernel(&b)));
        let t = tup(&label("l", n, &a), &label("l", m, &b));
        prop_assert!(same(&lookup(&t, "l"), &or(&a, &b)));
    }

    /// When no tuple of `t` has a box starting with the label (decided by the model).
    #[test]
    fn rule_8_10_missing_label(t in expr(), l in 0..LOOKUPS.len()) {
        let l = LOOKUPS[l];
        let missing = support::get(l, &meaning(&t)).is_empty();
        prop_assert_eq!(same(&lookup(&kernel(&t), l), &nothing()), missing);
    }

    #[test]
    fn rule_8_11_lift_lookup(t in expr(), l in 0..LOOKUPS.len()) {
        let (t, l) = (kernel(&t), LOOKUPS[l]);
        prop_assert!(same(&up_term(&lookup(&t, l)), &lookup(&up_term(&t), l)));
    }

    /// Given `a within b` (made to hold).
    #[test]
    fn rule_8_12_lookup_monotone((a, extra) in pair(), l in 0..LOOKUPS.len()) {
        let (a, l) = (kernel(&a), LOOKUPS[l]);
        let b = or(&a, &kernel(&extra));
        prop_assert!(within(&a, &b));
        prop_assert!(within(&lookup(&a, l), &lookup(&b, l)));
    }

    /// Given `t :: T` (made to hold).
    #[test]
    fn rule_8_13_lookup_typed((t, extra) in pair(), l in 0..LOOKUPS.len()) {
        let (t, l) = (kernel(&t), LOOKUPS[l]);
        let big_t = or(&up_term(&t), &kernel(&extra));
        prop_assert!(has(&t, &big_t));
        prop_assert!(has(&lookup(&t, l), &lookup(&big_t, l)));
    }
}

fn x() -> Term {
    named("x", 0)
}

fn y() -> Term {
    named("y", 0)
}

#[test]
fn box_of_sum_is_sum_of_boxes() {
    let b = boxed_term(&or(&x(), &y()));
    assert_eq!(b.to_string(), "{x@0} | {y@0}");
}

#[test]
fn box_of_zero_is_zero() {
    assert_eq!(boxed_term(&nothing()).to_string(), "!");
}

#[test]
fn empty_box_is_one_alternative() {
    let b = boxed_term(&unit());
    assert_eq!(alternatives(&b).len(), 1);
    assert_eq!(b.to_string(), "{}");
}

#[test]
fn lookup_of_field() {
    assert_eq!(lookup(&label("x", 0, &y()), "x"), y());
    assert_eq!(label("x", 0, &y()).to_string(), "{x@0, y@0}");
}

#[test]
fn missing_label_is_zero() {
    assert_eq!(lookup(&label("x", 0, &y()), "z").to_string(), "!");
}

#[test]
fn label_twice_is_sum() {
    let t = tup(&label("l", 0, &x()), &label("l", 0, &y()));
    assert_eq!(lookup(&t, "l").to_string(), "x@0 | y@0");
}

#[test]
fn label_on_two_levels_found_by_one_lookup() {
    let t = tup(&label("l", 0, &x()), &label("l", 3, &y()));
    assert!(same(&lookup(&t, "l"), &or(&x(), &y())));
}

#[test]
fn projection_of_unit_is_zero() {
    assert_eq!(at(&unit(), 0).to_string(), "!");
    assert_eq!(at(&tup(&x(), &y()), 1), y());
}

#[test]
fn box_typed_exactly_when_content_typed() {
    let a = number(1.0, 0);
    assert!(has(&boxed_term(&a), &boxed_term(&num_type(1))));
    assert!(!has(&boxed_term(&a), &boxed_term(&a)));
    assert!(!has(&boxed_term(&x()), &boxed_term(&num_type(1))));
}

#[test]
fn field_typed_with_label_one_level_up() {
    let e = number(1.0, 0);
    assert!(has(&label("l", 0, &e), &label("l", 1, &num_type(1))));
    assert!(!has(&label("l", 0, &e), &label("l", 0, &num_type(1))));
}
