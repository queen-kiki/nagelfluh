//! The part of an argument that fits a domain (SPEC section 10, `Term.beta`), against the
//! reference's set intersection (`support::program::restrict`), and `lower`. Arguments hold no
//! universe where they are compared with the reference: the reference cannot divide a universe.
//! Over 300 lines: a fixed case for each rule of `fitting.rs` beside the properties.

use nagelfluh::kernel::{
    Fit, Program, Term, arrow, atom_at, boxed, evaluate, fits, lift, named, nothing, num_type,
    number, part, repeated, sum, tuple, unit, univ, within,
};
use proptest::{prelude::*, strategy::ValueTree, test_runner::TestRunner};

mod support;

use support::{Lang, Letter, outcome, program::restrict};

const NUMBERS: [f64; 2] = [1.0, 2.5];
const TEXTS: [&str; 1] = ["unwritten"];
const DEPTH: u32 = 2;
/// Pairs sampled for the rate of unknown parts.
const SAMPLES: usize = 2000;

#[derive(Clone, Copy, Debug)]
enum Atom {
    Name(&'static str, u32),
    One(u32),
    NumType(u32),
    Univ(u32),
    Unit,
}

const ARGUMENT_ATOMS: [Atom; 7] = [
    Atom::Name("x", 0),
    Atom::Name("y", 0),
    Atom::One(0),
    Atom::NumType(1),
    Atom::Name("x", 1),
    Atom::One(1),
    Atom::Unit,
];
const DOMAIN_ATOMS: [Atom; 8] = [
    Atom::Name("x", 1),
    Atom::Name("y", 1),
    Atom::One(1),
    Atom::One(2),
    Atom::NumType(1),
    Atom::NumType(2),
    Atom::Name("x", 2),
    Atom::Unit,
];

fn atom(a: Atom) -> Term {
    match a {
        Atom::Name(n, level) => named(n, level),
        Atom::One(level) => number(1.0, level),
        Atom::NumType(level) => num_type(level),
        Atom::Univ(index) => univ(index),
        Atom::Unit => unit(),
    }
}

fn letters_of(a: Atom) -> Lang<Letter> {
    match a {
        Atom::Name(n, level) => support::letters(&[Letter::Name(n.into(), level)]),
        Atom::One(level) => support::letters(&[Letter::Number(1f64.to_bits(), level)]),
        Atom::NumType(level) => {
            let numbers: Vec<_> = NUMBERS
                .iter()
                .map(|v| Letter::Number(v.to_bits(), level))
                .collect();
            support::letters(&numbers)
        }
        Atom::Univ(index) => support::letters(&[Letter::Univ(index)]),
        Atom::Unit => support::one(),
    }
}

#[derive(Clone, Debug)]
enum Expr {
    Atom(Atom),
    Tup(Box<Expr>, Box<Expr>),
    Sum(Box<Expr>, Box<Expr>),
    Box(Box<Expr>),
}

fn expr(atoms: Vec<Atom>) -> impl Strategy<Value = Expr> {
    let leaf = (0..atoms.len()).prop_map(move |i| Expr::Atom(atoms[i]));
    leaf.prop_recursive(DEPTH, 8, 2, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(|(a, b)| Expr::Tup(a.into(), b.into())),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| Expr::Sum(a.into(), b.into())),
            inner.prop_map(|a| Expr::Box(a.into())),
        ]
    })
}

fn argument() -> impl Strategy<Value = Expr> {
    expr(ARGUMENT_ATOMS.to_vec())
}

fn domain_with_universes() -> impl Strategy<Value = Expr> {
    let atoms = DOMAIN_ATOMS.iter().copied();
    expr(atoms.chain([Atom::Univ(0), Atom::Univ(1)]).collect())
}

fn kernel(e: &Expr) -> Term {
    match e {
        Expr::Atom(a) => atom(*a),
        Expr::Tup(a, b) => tuple(&[kernel(a), kernel(b)]).unwrap(),
        Expr::Sum(a, b) => sum(&[kernel(a), kernel(b)]).unwrap(),
        Expr::Box(a) => boxed(&kernel(a)).unwrap(),
    }
}

fn meaning(e: &Expr) -> Lang<Letter> {
    match e {
        Expr::Atom(a) => letters_of(*a),
        Expr::Tup(a, b) => support::tup(&meaning(a), &meaning(b)),
        Expr::Sum(a, b) => support::sum(&meaning(a), &meaning(b)),
        Expr::Box(a) => support::boxed(&meaning(a)),
    }
}

fn read(term: &Term) -> Lang<Letter> {
    let values = support::read::Values {
        numbers: &NUMBERS,
        texts: &TEXTS,
    };
    support::read::read(term, &values)
}

fn up(a: &Term) -> Term {
    lift(a).unwrap()
}

/// `(x :: domain) => x`.
fn identity_on(domain: &Term) -> Term {
    let program = Program::lambda(Program::Constant(domain.clone()), Program::Variable(0));
    evaluate(&program, &[]).unwrap()
}

fn fit(domain: &Term, x: &Term) -> Fit {
    let function = identity_on(domain);
    let (closure, ()) = function.get().unwrap();
    fits(closure, x).unwrap()
}

/// The reference's answer: all, nothing or part of the words of `x`.
fn reference_fit(x: &Lang<Letter>, domain: &Lang<Letter>) -> Fit {
    let fitting = restrict(x, domain);
    if fitting == *x {
        Fit::All
    } else if fitting.is_empty() {
        Fit::Nothing
    } else {
        Fit::Part
    }
}

proptest! {
    #[test]
    fn part_is_within_argument(x in argument(), d in domain_with_universes()) {
        let x = kernel(&x);
        prop_assert!(within(&outcome(part(&x, &kernel(&d)))?.term, &x));
    }

    /// Whenever rule 5 was not used.
    #[test]
    fn lift_of_exact_part_is_within_domain(x in argument(), d in domain_with_universes()) {
        let d = kernel(&d);
        let fitting = outcome(part(&kernel(&x), &d))?;
        prop_assert!(!fitting.exact || within(&up(&fitting.term), &d));
    }

    /// Equal to the reference's intersection when exact, containing it when not.
    #[test]
    fn part_is_the_largest(x in argument(), d in domain_with_universes()) {
        let fitting = outcome(part(&kernel(&x), &kernel(&d)))?;
        let reference = restrict(&meaning(&x), &meaning(&d));
        let kernel_part = read(&fitting.term);
        prop_assert!(support::within_patterns(&reference, &kernel_part));
        if fitting.exact {
            prop_assert!(support::within_patterns(&kernel_part, &reference));
        }
    }

    #[test]
    fn fits_agrees_with_reference(x in argument(), d in domain_with_universes()) {
        let answer = fit(&kernel(&d), &kernel(&x));
        if answer != Fit::Unknown {
            prop_assert_eq!(answer, reference_fit(&meaning(&x), &meaning(&d)));
        }
    }

    #[test]
    fn lower_of_lift(x in argument(), d in domain_with_universes()) {
        for term in [kernel(&x), kernel(&d)] {
            for word in nagelfluh::kernel::alternatives(&term) {
                for a in word {
                    prop_assert_eq!(a.lift_atom().lower_atom(), Some(a));
                }
            }
        }
    }
}

#[test]
fn rate_of_unknown_parts() {
    let mut runner = TestRunner::deterministic();
    let pairs = proptest::collection::vec((argument(), domain_with_universes()), SAMPLES);
    let pairs = pairs.new_tree(&mut runner).unwrap().current();
    let unknown = pairs
        .iter()
        .filter(|(x, d)| !part(&kernel(x), &kernel(d)).unwrap().exact)
        .count();
    println!("rule 5 (part unknown): {unknown} of {SAMPLES} random pairs");
}

#[test]
fn rule_1_whole_alternative_fits() {
    let domain = sum(&[named("x", 1), named("y", 1)]).unwrap();
    let x = sum(&[named("x", 0), named("z", 0)]).unwrap();
    assert_eq!(part(&x, &domain).unwrap().term, named("x", 0));
    assert_eq!(fit(&domain, &x), Fit::Part);
}

#[test]
fn rule_2_domain_one_level_down() {
    let fitting = part(&num_type(1), &number(1.0, 2)).unwrap();
    assert!(fitting.exact);
    assert_eq!(fitting.term, number(1.0, 1));
    assert_eq!(fit(&number(1.0, 2), &num_type(1)), Fit::Part);
}

#[test]
fn rule_3_position_by_position() {
    let x = tuple(&[num_type(1), number(1.0, 1)]).unwrap();
    let domain = tuple(&[number(1.0, 2), num_type(2)]).unwrap();
    let expected = tuple(&[number(1.0, 1), number(1.0, 1)]).unwrap();
    assert_eq!(part(&x, &domain).unwrap().term, expected);
}

#[test]
fn rule_4_box_of_a_base_type_against_a_box_of_a_literal() {
    let x = boxed(&num_type(1)).unwrap();
    let domain = boxed(&number(1.0, 2)).unwrap();
    assert_eq!(
        part(&x, &domain).unwrap().term,
        boxed(&number(1.0, 1)).unwrap()
    );
}

#[test]
fn rule_4_overlapping_boxes() {
    let x = boxed(&tuple(&[num_type(1), number(1.0, 0)]).unwrap()).unwrap();
    let domain = boxed(&tuple(&[number(1.0, 2), num_type(1)]).unwrap()).unwrap();
    let expected = boxed(&tuple(&[number(1.0, 1), number(1.0, 0)]).unwrap()).unwrap();
    assert_eq!(part(&x, &domain).unwrap().term, expected);
}

#[test]
fn rule_5_universe_kept_whole() {
    let domain = tuple(&[named("x", 1), named("y", 2)]).unwrap();
    let fitting = part(&univ(0), &domain).unwrap();
    assert!(!fitting.exact);
    assert_eq!(fitting.term, univ(0));
    assert_eq!(fit(&domain, &univ(0)), Fit::Unknown);
}

#[test]
fn universe_wider_than_the_domain_gives_the_domain_lowered() {
    assert_eq!(part(&univ(0), &named("x", 2)).unwrap().term, named("x", 1));
}

/// A function against an arrow: shown within, shown to share nothing, or unknown. The model
/// would keep exactly the steps that fit; the kernel does not build that function.
#[test]
fn function_against_an_arrow() {
    let f = identity_on(&named("x", 1));
    let cases = [
        (arrow(&named("x", 1), &univ(0)).unwrap(), Fit::All),
        (arrow(&named("y", 1), &univ(0)).unwrap(), Fit::Nothing),
        (
            arrow(
                &sum(&[named("x", 1), named("y", 1)]).unwrap(),
                &named("y", 1),
            )
            .unwrap(),
            Fit::Unknown,
        ),
    ];
    for (domain, expected) in cases {
        assert_eq!(fit(&domain, &f), expected, "{domain}");
    }
    assert_eq!(
        part(&f, &arrow(&named("y", 1), &univ(0)).unwrap())
            .unwrap()
            .term,
        nothing()
    );
}

#[test]
fn lower_of_lift_for_each_kind() {
    for a in [
        named("x", 0),
        number(1.0, 0),
        num_type(1),
        univ(0),
        boxed(&tuple(&[named("x", 0), num_type(1)]).unwrap()).unwrap(),
    ] {
        assert_eq!(up(&a).lower_atom(), Some(a));
    }
    assert_eq!(named("x", 0).lower_atom(), None);
    assert_eq!(repeated(&atom_at(0)).lower_atom(), None);
}
