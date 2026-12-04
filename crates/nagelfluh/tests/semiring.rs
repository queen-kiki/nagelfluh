//! The semiring of tuples and sums and the order `within` (SPEC sections 2 and 3), against a
//! reference: the set model of `Nagelfluh.lean` sections 1 to 3, written here over sets of
//! words of atom indices, independent of the kernel.

use std::collections::BTreeSet;

use nagelfluh::kernel::{
    AlgebraError, MAX_ALTERNATIVES, Term, alternatives, named, nothing, same, sum, tuple, unit,
    within,
};
use proptest::prelude::*;

/// The model: a term is a set of words; a letter is an index into `POOL`.
mod model {
    use std::collections::BTreeSet;

    pub type Lang = BTreeSet<Vec<usize>>;

    /// `!`
    pub fn zero() -> Lang {
        Lang::new()
    }

    /// `()`
    pub fn one() -> Lang {
        Lang::from([Vec::new()])
    }

    pub fn single(letter: usize) -> Lang {
        Lang::from([vec![letter]])
    }

    /// `a | b`: the union.
    pub fn sum(a: &Lang, b: &Lang) -> Lang {
        a.union(b).cloned().collect()
    }

    /// `a, b`: every concatenation `u ++ v`.
    pub fn tup(a: &Lang, b: &Lang) -> Lang {
        let mut words = Lang::new();
        for u in a {
            for v in b {
                words.insert(u.iter().chain(v).copied().collect());
            }
        }
        words
    }

    pub fn within(a: &Lang, b: &Lang) -> bool {
        a.is_subset(b)
    }
}

/// Names of the atoms the generator draws from; two levels of one name are different atoms.
const POOL: [(&str, u32); 4] = [("x", 0), ("y", 0), ("x", 1), ("z", 2)];
/// Nesting of generated expressions; keeps normal forms well under `MAX_ALTERNATIVES`.
const DEPTH: u32 = 4;

#[derive(Clone, Debug)]
enum Expr {
    Atom(usize),
    Unit,
    Zero,
    Tup(Box<Expr>, Box<Expr>),
    Sum(Box<Expr>, Box<Expr>),
}

fn expr() -> impl Strategy<Value = Expr> {
    let leaf = prop_oneof![
        4 => (0..POOL.len()).prop_map(Expr::Atom),
        1 => Just(Expr::Unit),
        1 => Just(Expr::Zero),
    ];
    leaf.prop_recursive(DEPTH, 16, 2, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(|(a, b)| Expr::Tup(a.into(), b.into())),
            (inner.clone(), inner).prop_map(|(a, b)| Expr::Sum(a.into(), b.into())),
        ]
    })
}

fn atom(index: usize) -> Term {
    let (name, level) = POOL[index];
    named(name, level)
}

fn tup(a: &Term, b: &Term) -> Term {
    tuple(&[a.clone(), b.clone()]).unwrap()
}

fn or(a: &Term, b: &Term) -> Term {
    sum(&[a.clone(), b.clone()]).unwrap()
}

fn kernel(e: &Expr) -> Term {
    match e {
        Expr::Atom(i) => atom(*i),
        Expr::Unit => unit(),
        Expr::Zero => nothing(),
        Expr::Tup(a, b) => tup(&kernel(a), &kernel(b)),
        Expr::Sum(a, b) => or(&kernel(a), &kernel(b)),
    }
}

fn meaning(e: &Expr) -> model::Lang {
    match e {
        Expr::Atom(i) => model::single(*i),
        Expr::Unit => model::one(),
        Expr::Zero => model::zero(),
        Expr::Tup(a, b) => model::tup(&meaning(a), &meaning(b)),
        Expr::Sum(a, b) => model::sum(&meaning(a), &meaning(b)),
    }
}

/// The kernel's alternatives read as a set of words over `POOL`.
fn read(term: &Term) -> model::Lang {
    let index = |a: &Term| (0..POOL.len()).find(|&i| atom(i) == *a).unwrap();
    alternatives(term)
        .iter()
        .map(|word| word.iter().map(index).collect())
        .collect()
}

fn terms3() -> impl Strategy<Value = (Expr, Expr, Expr)> {
    (expr(), expr(), expr())
}

proptest! {
    #[test]
    fn alternatives_are_the_meaning(e in expr()) {
        let term = kernel(&e);
        let words = alternatives(&term);
        prop_assert_eq!(read(&term), meaning(&e));
        prop_assert_eq!(words.len(), meaning(&e).len(), "no repeated alternative");
    }

    #[test]
    fn rule_2_1_tuple_associative((a, b, c) in terms3()) {
        let (a, b, c) = (kernel(&a), kernel(&b), kernel(&c));
        prop_assert!(same(&tup(&tup(&a, &b), &c), &tup(&a, &tup(&b, &c))));
    }

    #[test]
    fn rule_2_2_unit(a in expr()) {
        let a = kernel(&a);
        prop_assert!(same(&tup(&a, &unit()), &a));
        prop_assert!(same(&tup(&unit(), &a), &a));
    }

    #[test]
    fn rule_2_3_zero_annihilates(a in expr()) {
        let a = kernel(&a);
        prop_assert!(same(&tup(&a, &nothing()), &nothing()));
        prop_assert!(same(&tup(&nothing(), &a), &nothing()));
    }

    #[test]
    fn rule_2_4_sum_associative((a, b, c) in terms3()) {
        let (a, b, c) = (kernel(&a), kernel(&b), kernel(&c));
        prop_assert!(same(&or(&or(&a, &b), &c), &or(&a, &or(&b, &c))));
    }

    #[test]
    fn rule_2_5_sum_commutative(a in expr(), b in expr()) {
        let (a, b) = (kernel(&a), kernel(&b));
        prop_assert!(same(&or(&a, &b), &or(&b, &a)));
    }

    #[test]
    fn rule_2_6_zero_and_idempotence(a in expr()) {
        let a = kernel(&a);
        prop_assert!(same(&or(&a, &nothing()), &a));
        prop_assert!(same(&or(&a, &a), &a));
        prop_assert_eq!(alternatives(&or(&a, &a)).len(), alternatives(&a).len());
    }

    #[test]
    fn rule_2_7_distributes_left((a, b, c) in terms3()) {
        let (a, b, c) = (kernel(&a), kernel(&b), kernel(&c));
        prop_assert!(same(&tup(&a, &or(&b, &c)), &or(&tup(&a, &b), &tup(&a, &c))));
    }

    #[test]
    fn rule_2_8_distributes_right((a, b, c) in terms3()) {
        let (a, b, c) = (kernel(&a), kernel(&b), kernel(&c));
        prop_assert!(same(&tup(&or(&a, &b), &c), &or(&tup(&a, &c), &tup(&b, &c))));
    }

    #[test]
    fn rule_3_1_within_is_absorption(a in expr(), b in expr()) {
        let expected = model::within(&meaning(&a), &meaning(&b));
        let (a, b) = (kernel(&a), kernel(&b));
        prop_assert_eq!(within(&a, &b), expected);
        prop_assert_eq!(same(&or(&a, &b), &b), expected);
    }

    #[test]
    fn rule_3_2_reflexive(a in expr()) {
        let a = kernel(&a);
        prop_assert!(within(&a, &a));
    }

    #[test]
    fn rule_3_3_transitive((a, b, c) in terms3()) {
        let (a, b, c) = (kernel(&a), kernel(&b), kernel(&c));
        let c = or(&or(&a, &b), &c);
        let b = or(&a, &b);
        prop_assert!(within(&a, &b) && within(&b, &c) && within(&a, &c));
    }

    #[test]
    fn rule_3_4_antisymmetric(a in expr(), b in expr()) {
        let expected = meaning(&a) == meaning(&b);
        let (a, b) = (kernel(&a), kernel(&b));
        prop_assert_eq!(within(&a, &b) && within(&b, &a), expected);
        prop_assert_eq!(same(&a, &b), expected);
    }

    #[test]
    fn rule_3_5_zero_is_least(a in expr()) {
        prop_assert!(within(&nothing(), &kernel(&a)));
    }

    #[test]
    fn rule_3_6_sum_is_upper_bound(a in expr(), b in expr()) {
        let (a, b) = (kernel(&a), kernel(&b));
        prop_assert!(within(&a, &or(&a, &b)));
        prop_assert!(within(&b, &or(&a, &b)));
    }

    #[test]
    fn rule_3_7_sum_is_least_upper_bound((a, b, c) in terms3()) {
        let (a, b, c) = (kernel(&a), kernel(&b), kernel(&c));
        prop_assert_eq!(within(&or(&a, &b), &c), within(&a, &c) && within(&b, &c));
    }

    #[test]
    fn rule_3_8_tuple_monotone((a, b) in (expr(), expr()), (x, y) in (expr(), expr())) {
        let (a, b, x, y) = (kernel(&a), kernel(&b), kernel(&x), kernel(&y));
        let (big_a, big_b) = (or(&a, &x), or(&b, &y));
        prop_assert!(within(&tup(&a, &b), &tup(&big_a, &big_b)));
    }

    #[test]
    fn rule_3_9_sum_monotone((a, b) in (expr(), expr()), (x, y) in (expr(), expr())) {
        let (a, b, x, y) = (kernel(&a), kernel(&b), kernel(&x), kernel(&y));
        let (big_a, big_b) = (or(&a, &x), or(&b, &y));
        prop_assert!(within(&or(&a, &b), &or(&big_a, &big_b)));
    }
}

#[test]
fn unit_is_one_empty_alternative() {
    assert_eq!(alternatives(&unit()), vec![Vec::<Term>::new()]);
    assert_eq!(unit().to_string(), "()");
    assert_eq!(tuple(&[]).unwrap().to_string(), "()");
}

#[test]
fn zero_has_no_alternative() {
    assert!(alternatives(&nothing()).is_empty());
    assert_eq!(nothing().to_string(), "!");
    assert_eq!(sum(&[]).unwrap().to_string(), "!");
}

#[test]
fn tuple_with_zero_inside_is_zero() {
    let t = tuple(&[atom(0), nothing(), atom(1)]).unwrap();
    assert_eq!(t.to_string(), "!");
}

#[test]
fn repeat_in_a_sum_is_dropped() {
    let s = sum(&[atom(0), atom(1), atom(0)]).unwrap();
    assert_eq!(s.to_string(), "x@0 | y@0");
}

#[test]
fn one_element_tuple_is_the_element() {
    assert_eq!(tuple(&[atom(3)]).unwrap(), atom(3));
    assert_eq!(
        tuple(&[unit(), atom(3), unit()]).unwrap().to_string(),
        "z@2"
    );
}

#[test]
fn tuples_flatten_and_distribute_in_print() {
    let t = tuple(&[atom(0), or(&atom(1), &atom(2)), tup(&atom(3), &atom(0))]).unwrap();
    assert_eq!(t.to_string(), "x@0, y@0, z@2, x@0 | x@0, x@1, z@2, x@0");
}

#[test]
fn size_bound_is_an_error() {
    let names: Vec<String> = (0..MAX_ALTERNATIVES).map(|i| format!("a{i}")).collect();
    let wide = sum(&names.iter().map(|n| named(n, 0)).collect::<Vec<_>>()).unwrap();
    assert_eq!(alternatives(&wide).len(), MAX_ALTERNATIVES);
    let two = or(&atom(0), &atom(1));
    let error = tuple(&[wide.clone(), two.clone()]).unwrap_err();
    assert_eq!(
        error,
        AlgebraError::TooManyAlternatives {
            at: nagelfluh::kernel::Former::Tuple { part: 1 },
            limit: MAX_ALTERNATIVES
        }
    );
    assert!(sum(&[wide, two]).is_err());
}

#[test]
fn order_of_a_sum_does_not_matter() {
    let ab = or(&atom(0), &atom(1));
    let ba = or(&atom(1), &atom(0));
    assert!(same(&ab, &ba));
    let words: BTreeSet<_> = [read(&ab), read(&ba)].into_iter().collect();
    assert_eq!(words.len(), 1);
}
