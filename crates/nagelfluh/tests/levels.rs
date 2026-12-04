//! Levels, `lift`, literals, base types and `::` (SPEC sections 4 and 5), against the set model
//! (`support`). A base type means, in the model, every literal of its kind in the pool on its
//! level, and one literal of that kind that the generator never writes: without it, a sum of
//! all the pool's numbers would be the base type in the model but not in the kernel.

use nagelfluh::kernel::{
    BaseType, Literal, Named, Number, Term, Text, alternatives, lift, named, nothing, num_type,
    number, of_type, same, sum, text, text_type, tuple, unit, within,
};
use proptest::prelude::*;

mod support;

use support::Lang;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Letter {
    Name(String, u32),
    /// The bit pattern of the number.
    Number(u64, u32),
    Text(String, u32),
}

fn up(letter: &Letter) -> Letter {
    match letter {
        Letter::Name(n, level) => Letter::Name(n.clone(), level + 1),
        Letter::Number(v, level) => Letter::Number(*v, level + 1),
        Letter::Text(t, level) => Letter::Text(t.clone(), level + 1),
    }
}

#[derive(Clone, Copy, Debug)]
enum Atom {
    Name(&'static str, u32),
    Number(f64, u32),
    Text(&'static str, u32),
    NumType(u32),
    TextType(u32),
}

const POOL: [Atom; 11] = [
    Atom::Name("x", 0),
    Atom::Name("x", 1),
    Atom::Name("y", 0),
    Atom::Number(1.0, 0),
    Atom::Number(2.0, 0),
    Atom::Number(1.0, 1),
    Atom::Text("a", 0),
    Atom::NumType(1),
    Atom::NumType(2),
    Atom::TextType(1),
    Atom::TextType(2),
];
/// Values of the pool's literals, and the one value per kind the pool never writes.
const NUMBERS: [f64; 3] = [1.0, 2.0, 7.5];
const TEXTS: [&str; 2] = ["a", "unwritten"];
/// Nesting of generated expressions.
const DEPTH: u32 = 4;

fn atom(a: Atom) -> Term {
    match a {
        Atom::Name(n, level) => named(n, level),
        Atom::Number(v, level) => number(v, level),
        Atom::Text(t, level) => text(t, level),
        Atom::NumType(level) => num_type(level),
        Atom::TextType(level) => text_type(level),
    }
}

/// The letters an atom stands for in the model.
fn letters_of(a: Atom) -> Vec<Letter> {
    match a {
        Atom::Name(n, level) => vec![Letter::Name(n.into(), level)],
        Atom::Number(v, level) => vec![Letter::Number(v.to_bits(), level)],
        Atom::Text(t, level) => vec![Letter::Text(t.into(), level)],
        Atom::NumType(level) => NUMBERS
            .iter()
            .map(|v| Letter::Number(v.to_bits(), level))
            .collect(),
        Atom::TextType(level) => TEXTS
            .iter()
            .map(|t| Letter::Text((*t).into(), level))
            .collect(),
    }
}

/// A kernel atom read back as the atom it is.
fn read_atom(term: &Term) -> Atom {
    if let Some((n, ())) = term.get::<Named>() {
        return Atom::Name(n.name.to_string().leak(), n.level);
    }
    if let Some((l, ())) = term.get::<Literal<Number>>() {
        return Atom::Number(l.value.0, l.level);
    }
    if let Some((l, ())) = term.get::<Literal<Text>>() {
        return Atom::Text(l.value.0.to_string().leak(), l.level);
    }
    if let Some((b, ())) = term.get::<BaseType<Number>>() {
        return Atom::NumType(b.level);
    }
    if let Some((b, ())) = term.get::<BaseType<Text>>() {
        return Atom::TextType(b.level);
    }
    panic!("unknown atom {term}")
}

/// The kernel's alternatives read as a set of words of the model.
fn read(term: &Term) -> Lang<Letter> {
    let mut all = Lang::new();
    for word in alternatives(term) {
        let mut words = support::one();
        for a in &word {
            words = support::tup(&words, &support::letters(&letters_of(read_atom(a))));
        }
        all = support::sum(&all, &words);
    }
    all
}

#[derive(Clone, Debug)]
enum Expr {
    Atom(Atom),
    Unit,
    Zero,
    Tup(Box<Expr>, Box<Expr>),
    Sum(Box<Expr>, Box<Expr>),
    Lift(Box<Expr>),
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
            inner.prop_map(|a| Expr::Lift(a.into())),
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
    }
}

fn pair() -> impl Strategy<Value = (Expr, Expr)> {
    (expr(), expr())
}

proptest! {
    #[test]
    fn alternatives_are_the_meaning(e in expr()) {
        prop_assert_eq!(read(&kernel(&e)), meaning(&e));
    }

    #[test]
    fn rule_4_1_lift_injective((a, b) in pair()) {
        let (a, b) = (kernel(&a), kernel(&b));
        prop_assert_eq!(same(&up_term(&a), &up_term(&b)), same(&a, &b));
    }

    #[test]
    fn rule_4_2_lift_sum((a, b) in pair()) {
        let (a, b) = (kernel(&a), kernel(&b));
        prop_assert!(same(&up_term(&or(&a, &b)), &or(&up_term(&a), &up_term(&b))));
    }

    #[test]
    fn rule_4_3_lift_tuple((a, b) in pair()) {
        let (a, b) = (kernel(&a), kernel(&b));
        prop_assert!(same(&up_term(&tup(&a, &b)), &tup(&up_term(&a), &up_term(&b))));
    }

    #[test]
    fn rule_4_7_lift_keeps_within((a, b) in pair()) {
        let expected = support::within(&meaning(&a), &meaning(&b));
        let (a, b) = (kernel(&a), kernel(&b));
        prop_assert_eq!(within(&up_term(&a), &up_term(&b)), expected);
        prop_assert_eq!(within(&a, &b), expected);
    }

    #[test]
    fn rule_5_1_of_type_is_lift_within((e, t) in pair()) {
        let expected = support::within(&support::lift(&meaning(&e), up), &meaning(&t));
        prop_assert_eq!(has(&kernel(&e), &kernel(&t)), expected);
    }

    /// Given `a :: A` and `b :: B` (made to hold by widening `A` and `B`).
    #[test]
    fn rule_5_2_tuple_of_typed((a, b) in pair(), (x, y) in pair()) {
        let (a, b) = (kernel(&a), kernel(&b));
        let big_a = or(&kernel(&x), &up_term(&a));
        let big_b = or(&kernel(&y), &up_term(&b));
        prop_assert!(has(&a, &big_a) && has(&b, &big_b));
        prop_assert!(has(&tup(&a, &b), &tup(&big_a, &big_b)));
    }

    #[test]
    fn rule_5_3_sum_typed((a, b) in pair(), t in expr()) {
        let (a, b, t) = (kernel(&a), kernel(&b), kernel(&t));
        prop_assert_eq!(has(&or(&a, &b), &t), has(&a, &t) && has(&b, &t));
    }

    #[test]
    fn rule_5_5_zero_has_every_type(t in expr()) {
        prop_assert!(has(&nothing(), &kernel(&t)));
    }

    #[test]
    fn rule_5_6_typed_by_lift((x, a) in pair()) {
        let (x, a) = (kernel(&x), kernel(&a));
        prop_assert_eq!(has(&x, &up_term(&a)), within(&x, &a));
    }

    /// Given `e :: T` and `T within T'` (both made to hold).
    #[test]
    fn rule_5_7_wider_type((e, extra) in pair()) {
        let e = kernel(&e);
        let t = up_term(&e);
        let wider = or(&t, &kernel(&extra));
        prop_assert!(has(&e, &t) && within(&t, &wider));
        prop_assert!(has(&e, &wider));
    }

    /// Given `e :: T` and `e' within e` (both made to hold).
    #[test]
    fn rule_5_8_narrower_term((narrow, extra) in pair(), t in expr()) {
        let narrow = kernel(&narrow);
        let e = or(&narrow, &kernel(&extra));
        let t = or(&up_term(&e), &kernel(&t));
        prop_assert!(has(&e, &t) && within(&narrow, &e));
        prop_assert!(has(&narrow, &t));
    }

    #[test]
    fn rule_5_9_atom_one_level_up(i in 0..POOL.len()) {
        let a = atom(POOL[i]);
        prop_assert!(has(&a, &up_term(&a)));
    }

    #[test]
    fn rule_5_10_atom_not_its_own_type(i in 0..POOL.len()) {
        let a = atom(POOL[i]);
        prop_assert!(!has(&a, &a));
    }

    /// `P` is "is a number" or "is a text"; a literal on level n has the base type on n+1.
    /// Here `P@n` of the SPEC is the base type printed with level n+1.
    #[test]
    fn rule_5_11_base_type_holds_its_kind(i in 0..POOL.len(), level in 0u32..3) {
        let a = POOL[i];
        let (is_number, is_text, at) = match a {
            Atom::Number(_, l) => (true, false, l),
            Atom::Text(_, l) => (false, true, l),
            Atom::Name(_, l) => (false, false, l),
            // A base type is a sum of literals of its kind on its level, so it has the base type
            // one level up, as they do.
            Atom::NumType(l) => (true, false, l),
            Atom::TextType(l) => (false, true, l),
        };
        let on_level = at == level;
        prop_assert_eq!(has(&atom(a), &num_type(level + 1)), is_number && on_level);
        prop_assert_eq!(has(&atom(a), &text_type(level + 1)), is_text && on_level);
    }
}

#[test]
fn rule_4_4_lift_unit_and_zero() {
    assert!(same(&up_term(&unit()), &unit()));
    assert!(same(&up_term(&nothing()), &nothing()));
}

#[test]
fn rule_4_5_lift_named() {
    assert_eq!(up_term(&named("x", 2)), named("x", 3));
    assert_eq!(up_term(&number(1.0, 0)), number(1.0, 1));
    assert_eq!(up_term(&text("a", 0)), text("a", 1));
}

#[test]
fn rule_5_4_unit_has_unit_type() {
    assert!(has(&unit(), &unit()));
}

#[test]
fn rule_5_12_lift_of_names() {
    let t = or(&named("t", 0), &named("f", 0));
    let lifted = up_term(&t);
    assert!(same(&lifted, &or(&named("t", 1), &named("f", 1))));
    assert!(!same(&lifted, &t));
}

#[test]
fn name_has_type_one_level_up_not_its_own() {
    assert!(has(&named("x", 3), &named("x", 4)));
    assert!(!has(&named("x", 3), &named("x", 3)));
}

#[test]
fn zero_has_any_type() {
    assert!(has(&nothing(), &named("x", 0)));
    assert!(has(&nothing(), &nothing()));
}

#[test]
fn number_has_num_not_text() {
    assert!(has(&number(1.0, 0), &num_type(1)));
    assert!(!has(&number(1.0, 0), &text_type(1)));
    assert!(has(&text("a", 0), &text_type(1)));
}

#[test]
fn literal_beside_its_base_type_is_absorbed() {
    let lifted = number(1.0, 1);
    assert_eq!(or(&lifted, &num_type(1)).to_string(), "Num");
    assert_eq!(or(&num_type(1), &lifted).to_string(), "Num");
    let both = sum(&[number(1.0, 1), named("x", 0), number(2.0, 1), num_type(1)]).unwrap();
    assert_eq!(both.to_string(), "Num | x@0");
}

#[test]
fn lift_of_base_type_is_one_level_up() {
    assert_eq!(up_term(&num_type(1)), num_type(2));
    assert_eq!(up_term(&num_type(1)).to_string(), "Num@2");
}

#[test]
fn printing() {
    assert_eq!(number(1.5, 0).to_string(), "1.5");
    assert_eq!(number(1.0, 2).to_string(), "1.0@2");
    assert_eq!(text("hi", 0).to_string(), "\"hi\"");
    assert_eq!(text_type(1).to_string(), "Text");
    assert_eq!(num_type(0).to_string(), "Num@0");
    assert_eq!(
        tup(&number(1.0, 1), &named("x", 0)).to_string(),
        "1.0@1, x@0"
    );
}

#[test]
fn numbers_compare_by_bits() {
    assert!(!same(&number(0.0, 0), &number(-0.0, 0)));
    assert!(same(&number(f64::NAN, 0), &number(f64::NAN, 0)));
}
