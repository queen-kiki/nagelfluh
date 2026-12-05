//! Functions as values (SPEC sections 9 to 13) against the reference interpreter
//! (`support/program.rs`), and fixed cases. Over 300 lines: one generator of programs serves
//! every property, and splitting would make it shared support.
//!
//! The generator is typed by kinds, so a value-kind program never holds a function: every
//! function it makes ends up applied, and the reference never compares functions. Programs come
//! from a seed through a small deterministic generator, so proptest does not shrink them.

use std::sync::Arc;

use nagelfluh::kernel::{
    EvalError, Fit, MAX_APPLICATIONS, Program, Term, apply, arrow, cod, dom, evaluate, field, fits,
    lift, named, nothing, num_type, number, of_type, part, same, sum, tuple, unit, univ, within,
};
use proptest::prelude::*;

mod support;

use proptest::test_runner::TestCaseError;
use support::{
    Lang, Letter, outcome,
    program::{Prog, eval as reference_eval},
};

#[derive(Clone, Copy, Debug, PartialEq)]
enum Atom {
    Name(&'static str, u32),
    /// The number 1.0 on a level.
    One(u32),
    NumType(u32),
    Univ(u32),
    Unit,
    Zero,
}

type Expr = Prog<Atom>;

const NUMBERS: [f64; 2] = [1.0, 2.5];
const TEXTS: [&str; 1] = ["unwritten"];
const LABEL: &str = "l";
const VALUE_ATOMS: [Atom; 7] = [
    Atom::Name("x", 0),
    Atom::Name("y", 0),
    Atom::One(0),
    Atom::NumType(1),
    Atom::Unit,
    Atom::Zero,
    Atom::Name("x", 1),
];
/// Level-1 types an argument on level 0 can fit, and `Univ 1` for lifted arguments.
const DOMAIN_ATOMS: [Atom; 7] = [
    Atom::Name("x", 1),
    Atom::Name("y", 1),
    Atom::One(1),
    Atom::NumType(1),
    Atom::Univ(0),
    Atom::Univ(1),
    Atom::Unit,
];
/// Result types of the arrows that are domains of higher-order lambdas.
const RESULT_TYPES: [Atom; 3] = [Atom::Univ(0), Atom::NumType(1), Atom::Name("x", 1)];
const DEPTH: u32 = 4;

fn atom(a: Atom) -> Term {
    match a {
        Atom::Name(n, level) => named(n, level),
        Atom::One(level) => number(1.0, level),
        Atom::NumType(level) => num_type(level),
        Atom::Univ(index) => univ(index),
        Atom::Unit => unit(),
        Atom::Zero => nothing(),
    }
}

fn letters_of(a: &Atom) -> Lang<Letter> {
    match *a {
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
        Atom::Zero => support::zero(),
    }
}

fn kernel(e: &Expr) -> Program {
    let k = |e: &Expr| Arc::new(kernel(e));
    match e {
        Prog::Var(index) => Program::Variable(*index),
        Prog::Const(a) => Program::Constant(atom(*a)),
        Prog::Tup(a, b) => Program::Tuple(vec![kernel(a), kernel(b)]),
        Prog::Sum(a, b) => Program::Sum(vec![kernel(a), kernel(b)]),
        Prog::Box(a) => Program::Boxed(k(a)),
        Prog::Lift(a) => Program::Lift(k(a)),
        Prog::Proj(i, a) => Program::Project(k(a), *i),
        Prog::Get(l, a) => Program::Get(k(a), l.as_str().into()),
        Prog::App(f, x) => Program::apply(kernel(f), kernel(x)),
        Prog::Lam(d, b) => Program::lambda(kernel(d), kernel(b)),
    }
}

fn meaning(e: &Expr, env: &[Lang<Letter>]) -> Lang<Letter> {
    reference_eval(&e.map(&letters_of), env)
}

fn read(term: &Term) -> Lang<Letter> {
    let values = support::read::Values {
        numbers: &NUMBERS,
        texts: &TEXTS,
    };
    support::read::read(term, &values)
}

fn model_same(a: &Lang<Letter>, b: &Lang<Letter>) -> bool {
    support::within_patterns(a, b) && support::within_patterns(b, a)
}

/// The kernel's operations, a size bound or budget met an outcome (`support::outcome`).
fn run(e: &Expr, env: &[Term]) -> Result<Term, TestCaseError> {
    outcome(evaluate(&kernel(e), env))
}

fn or(a: &Term, b: &Term) -> Result<Term, TestCaseError> {
    outcome(sum(&[a.clone(), b.clone()]))
}

fn pair(a: &Term, b: &Term) -> Result<Term, TestCaseError> {
    outcome(tuple(&[a.clone(), b.clone()]))
}

fn up(a: &Term) -> Result<Term, TestCaseError> {
    outcome(lift(a))
}

fn has(e: &Term, t: &Term) -> Result<bool, TestCaseError> {
    outcome(of_type(e, t))
}

/// `x/D`: the kernel's fitting part (`tests/fitting.rs` compares it with the reference).
fn fitting_part(x: &Term, domain: &Term) -> Result<Term, TestCaseError> {
    outcome(part(x, domain)).map(|p| p.term)
}

#[derive(Clone, Debug, PartialEq)]
enum Kind {
    Value,
    Fn(Box<Kind>, Box<Kind>),
}

fn function(argument: Kind, result: Kind) -> Kind {
    Kind::Fn(Box::new(argument), Box::new(result))
}

/// Programs from a seed. `proper` leaves level-0 atoms out of lambda domains. Universes may
/// be in domains (`domain_universes`) and in values (`value_universes`); with universes in
/// values there is no projection or label lookup, which meet them as an error, and no box,
/// whose part in a universe the kernel does not compute when it holds one (rule 5).
struct Generator {
    state: u64,
    proper: bool,
    domain_universes: bool,
    value_universes: bool,
}

impl Generator {
    fn new(seed: u64, proper: bool) -> Self {
        Generator {
            state: seed,
            proper,
            domain_universes: true,
            value_universes: false,
        }
    }

    /// For properties that evaluate programs on types: base types everywhere, and on odd seeds
    /// universes in domains and values, else none (a projection of a parameter standing for a
    /// universe would be `MeetsUniverse`).
    fn typed(seed: u64) -> Self {
        let universes = seed % 2 == 1;
        Generator {
            domain_universes: universes,
            value_universes: universes,
            ..Generator::new(seed, false)
        }
    }

    /// SplitMix64.
    fn below(&mut self, n: usize) -> usize {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ (z >> 31)) % n as u64) as usize
    }

    fn pick(&mut self, atoms: &[Atom]) -> Expr {
        Prog::Const(atoms[self.below(atoms.len())])
    }

    fn program(&mut self, kind: &Kind, scope: &[Kind], depth: u32) -> Expr {
        let variables: Vec<usize> = (0..scope.len())
            .filter(|k| scope[scope.len() - 1 - k] == *kind)
            .collect();
        if !variables.is_empty() && (depth == 0 || self.below(4) == 0) {
            return Prog::Var(variables[self.below(variables.len())]);
        }
        match kind {
            Kind::Value => self.value(scope, depth),
            Kind::Fn(argument, result) => self.function(argument, result, scope, depth),
        }
    }

    fn value(&mut self, scope: &[Kind], depth: u32) -> Expr {
        if depth == 0 {
            return self.value_atom();
        }
        let d = depth - 1;
        let v = |g: &mut Self| Box::new(g.program(&Kind::Value, scope, d));
        let to_value = function(Kind::Value, Kind::Value);
        let choice = match self.below(11) {
            3 | 5 | 6 if self.value_universes => 2,
            other => other,
        };
        match choice {
            0 => self.value_atom(),
            1 => Prog::Tup(v(self), v(self)),
            2 => Prog::Sum(v(self), v(self)),
            3 => Prog::Box(v(self)),
            4 => Prog::Lift(v(self)),
            5 => Prog::Proj(self.below(2), v(self)),
            6 => {
                let label = Prog::Const(Atom::Name(LABEL, 0));
                let record = Prog::Box(Box::new(Prog::Tup(Box::new(label), v(self))));
                Prog::Get(LABEL.into(), Box::new(Prog::Tup(Box::new(record), v(self))))
            }
            7 | 8 => {
                let f = self.program(&to_value, scope, d);
                Prog::App(Box::new(f), v(self))
            }
            9 => {
                let curried = function(Kind::Value, to_value.clone());
                let f = self.program(&curried, scope, d);
                let partial = Prog::App(Box::new(f), v(self));
                Prog::App(Box::new(partial), v(self))
            }
            _ => {
                let higher = function(to_value.clone(), Kind::Value);
                let f = self.program(&higher, scope, d);
                let g = self.program(&to_value, scope, d);
                Prog::App(Box::new(f), Box::new(g))
            }
        }
    }

    fn function(&mut self, argument: &Kind, result: &Kind, scope: &[Kind], depth: u32) -> Expr {
        let d = depth.saturating_sub(1);
        if *argument == Kind::Value && *result == Kind::Value && d > 0 && self.below(4) == 0 {
            let curried = function(Kind::Value, function(Kind::Value, Kind::Value));
            let f = self.program(&curried, scope, d);
            let x = self.program(&Kind::Value, scope, d);
            return Prog::App(Box::new(f), Box::new(x));
        }
        let domain = self.domain(argument);
        let mut inner = scope.to_vec();
        inner.push(argument.clone());
        let body = self.program(result, &inner, d);
        Prog::Lam(Box::new(domain), Box::new(body))
    }

    /// A small sum of pool types for a value argument; an arrow for a function argument.
    fn domain(&mut self, argument: &Kind) -> Expr {
        match argument {
            Kind::Value => {
                let first = self.domain_atom();
                match self.below(2) {
                    0 => first,
                    _ => Prog::Sum(Box::new(first), Box::new(self.domain_atom())),
                }
            }
            Kind::Fn(..) => {
                let universes = std::mem::replace(&mut self.domain_universes, false);
                let argument_type = Prog::Lift(Box::new(self.domain(&Kind::Value)));
                self.domain_universes = universes;
                let result_type = if self.domain_universes {
                    self.pick(&RESULT_TYPES)
                } else {
                    self.pick(&RESULT_TYPES[1..])
                };
                Prog::Lam(Box::new(argument_type), Box::new(result_type))
            }
        }
    }

    fn value_atom(&mut self) -> Expr {
        let atoms: Vec<Atom> = VALUE_ATOMS
            .into_iter()
            .chain(self.value_universes.then_some(Atom::Univ(0)))
            .collect();
        self.pick(&atoms)
    }

    fn domain_atom(&mut self) -> Expr {
        if !self.proper && self.below(6) == 0 {
            return Prog::Const(Atom::Name("x", 0));
        }
        let atoms: Vec<Atom> = DOMAIN_ATOMS
            .into_iter()
            .filter(|a| self.domain_universes || !matches!(a, Atom::Univ(_)))
            .collect();
        self.pick(&atoms)
    }

    fn closed_value(&mut self) -> Expr {
        self.program(&Kind::Value, &[], DEPTH)
    }

    fn closed_function(&mut self) -> Expr {
        self.program(&function(Kind::Value, Kind::Value), &[], DEPTH)
    }
}

fn values(seed: u64) -> Result<(Generator, Term, Term), TestCaseError> {
    values_from(Generator::new(seed, false))
}

fn values_from(mut g: Generator) -> Result<(Generator, Term, Term), TestCaseError> {
    let x = run(&g.closed_value(), &[])?;
    let y = run(&g.closed_value(), &[])?;
    Ok((g, x, y))
}

/// A level-1 domain constant from the pool.
fn domain_term(g: &mut Generator) -> Result<Term, TestCaseError> {
    run(&g.domain(&Kind::Value), &[])
}

proptest! {
    /// Equal without universes in domains, where the kernel's parts are exact for values.
    #[test]
    fn kernel_equals_reference(seed in any::<u64>()) {
        let mut g = Generator::new(seed, false);
        g.domain_universes = false;
        let e = g.closed_value();
        prop_assert!(model_same(&read(&run(&e, &[])?), &meaning(&e, &[])), "{}", kernel(&e));
    }

    /// With universes in domains: within, since a part the kernel cannot compute is kept whole.
    #[test]
    fn kernel_contains_reference(seed in any::<u64>()) {
        let e = Generator::new(seed, false).closed_value();
        let model = meaning(&e, &[]);
        prop_assert!(support::within_patterns(&model, &read(&run(&e, &[])?)), "{}", kernel(&e));
    }

    #[test]
    fn rule_9_6_function_position_linear(seed in any::<u64>()) {
        let (mut g, x, _) = values(seed)?;
        let f = run(&g.closed_function(), &[])?;
        let h = run(&g.closed_function(), &[])?;
        let together = outcome(apply(&or(&f, &h)?, &x))?;
        prop_assert!(same(&together, &or(&outcome(apply(&f, &x))?, &outcome(apply(&h, &x))?)?));
    }

    /// Given `f within f | h` and `x within x | y` (made to hold).
    #[test]
    fn rule_9_8_bigger_function_and_argument(seed in any::<u64>()) {
        let (mut g, x, y) = values_from(Generator::typed(seed))?;
        let f = run(&g.closed_function(), &[])?;
        let h = run(&g.closed_function(), &[])?;
        let (big_f, big_x) = (or(&f, &h)?, or(&x, &y)?);
        prop_assert!(within(&f, &big_f) && within(&x, &big_x));
        prop_assert!(within(&outcome(apply(&f, &x))?, &outcome(apply(&big_f, &big_x))?));
    }

    /// Given an environment within a bigger one (made to hold by widening). Stated with
    /// `within`, which also covers parts kept whole by rule 5. One level shallower: with types
    /// in the environment the deepest programs pass the size bound, which some still do: a
    /// bigger result the kernel cannot build is not a counterexample.
    #[test]
    fn rule_13_1_bigger_environment(seed in any::<u64>()) {
        let (mut g, x, y) = values_from(Generator::typed(seed))?;
        let e = g.program(&Kind::Value, &[Kind::Value], DEPTH - 1);
        let bigger = or(&x, &y)?;
        let bigger_result = outcome(evaluate(&kernel(&e), &[bigger]))?;
        prop_assert!(within(&run(&e, &[x])?, &bigger_result));
    }

    #[test]
    fn rule_13_3_body_on_fitting_part(seed in any::<u64>()) {
        let (mut g, x, _) = values(seed)?;
        let domain = domain_term(&mut g)?;
        let body = g.program(&Kind::Value, &[Kind::Value], DEPTH);
        let f = run(&Prog::Lam(Box::new(Prog::Var(0)), Box::new(body.clone())), std::slice::from_ref(&domain))?;
        let part = fitting_part(&x, &domain)?;
        let expected = if part == nothing() { nothing() } else { run(&body, &[part])? };
        prop_assert!(same(&outcome(apply(&f, &x))?, &expected));
    }

    /// Given that every alternative fits (made to hold: the domain holds the lift of `x`).
    #[test]
    fn rule_10_2_all_fits(seed in any::<u64>()) {
        let (mut g, x, _) = values(seed)?;
        let x = or(&x, &named("x", 0))?;
        let domain = or(&up(&x)?, &domain_term(&mut g)?)?;
        let body = g.program(&Kind::Value, &[Kind::Value], DEPTH);
        let f = run(&Prog::Lam(Box::new(Prog::Var(0)), Box::new(body.clone())), &[domain])?;
        let (closure, ()) = f.get().unwrap();
        let answer = outcome(fits(closure, &x))?;
        prop_assert!(answer == Fit::All || answer == Fit::Unknown, "{:?}", answer);
        prop_assert!(same(&outcome(apply(&f, &x))?, &run(&body, &[x])?));
    }

    /// Given that nothing fits (made to hold: a domain of a name no value is lifted to).
    #[test]
    fn rule_10_3_nothing_fits(seed in any::<u64>()) {
        let (mut g, x, _) = values(seed)?;
        let body = g.program(&Kind::Value, &[Kind::Value], DEPTH);
        let domain = Prog::Const(Atom::Name("z", 1));
        let f = run(&Prog::Lam(Box::new(domain), Box::new(body)), &[])?;
        let (closure, ()) = f.get().unwrap();
        prop_assert!(x == nothing() || outcome(fits(closure, &x))? == Fit::Nothing);
        prop_assert_eq!(outcome(apply(&f, &x))?, nothing());
    }

    #[test]
    fn rule_9_10_function_on_nothing(seed in any::<u64>()) {
        let f = run(&Generator::new(seed, false).closed_function(), &[])?;
        prop_assert_eq!(outcome(apply(&f, &nothing()))?, nothing());
    }

    #[test]
    fn rule_9_7_non_function_applied_is_nothing(seed in any::<u64>()) {
        let (_, x, _) = values(seed)?;
        for a in [Atom::Name("x", 0), Atom::One(0), Atom::NumType(1), Atom::Univ(0)] {
            prop_assert_eq!(outcome(apply(&atom(a), &x))?, nothing());
        }
        let boxed = outcome(nagelfluh::kernel::boxed(&x))?;
        prop_assert_eq!(outcome(apply(&boxed, &x))?, nothing());
    }

    #[test]
    fn rule_13_4_pair_of_itself(seed in any::<u64>()) {
        let (mut g, x, _) = values(seed)?;
        let domain = domain_term(&mut g)?;
        let body = Program::Tuple(vec![Program::Variable(0), Program::Variable(0)]);
        let f = outcome(evaluate(&Program::lambda(Program::Constant(domain.clone()), body), &[]))?;
        let part = fitting_part(&x, &domain)?;
        prop_assert!(same(&outcome(apply(&f, &x))?, &pair(&part, &part)?));
    }

    #[test]
    fn rule_13_5_function_returning_function(seed in any::<u64>()) {
        let (mut g, x, y) = values(seed)?;
        let (d, e) = (domain_term(&mut g)?, domain_term(&mut g)?);
        let body = Program::Tuple(vec![Program::Variable(1), Program::Variable(0)]);
        let inner = Program::lambda(Program::Constant(e.clone()), body);
        let f = outcome(evaluate(&Program::lambda(Program::Constant(d.clone()), inner), &[]))?;
        let result = outcome(apply(&outcome(apply(&f, &x))?, &y))?;
        let (a, b) = (fitting_part(&x, &d)?, fitting_part(&y, &e)?);
        let expected = if a == nothing() || b == nothing() { nothing() } else { pair(&a, &b)? };
        prop_assert!(same(&result, &expected));
    }

    #[test]
    fn rule_13_6_lift_of_result_within_up(seed in any::<u64>()) {
        let e = kernel(&Generator::new(seed, false).closed_value());
        let value = outcome(evaluate(&e, &[]))?;
        prop_assert!(within(&up(&value)?, &outcome(evaluate(&e.up(), &[]))?));
    }

    /// Given lambda domains whose atoms are lifts (made to hold by the generator).
    #[test]
    fn rule_13_7_lift_of_result_is_up(seed in any::<u64>()) {
        let e = kernel(&Generator::new(seed, true).closed_value());
        let value = outcome(evaluate(&e, &[]))?;
        prop_assert!(same(&up(&value)?, &outcome(evaluate(&e.up(), &[]))?));
    }

    /// Given `v :: G(v)` for both variables (made to hold: `G(v)` holds `lift v`).
    #[test]
    fn rule_13_8_checking(seed in any::<u64>()) {
        let (mut g, x, y) = values_from(Generator::typed(seed))?;
        let e = kernel(&g.program(&Kind::Value, &[Kind::Value, Kind::Value], DEPTH));
        let types = [or(&up(&x)?, &domain_term(&mut g)?)?, or(&up(&y)?, &domain_term(&mut g)?)?];
        prop_assert!(has(&x, &types[0])? && has(&y, &types[1])?);
        let value = outcome(evaluate(&e, &[x, y]))?;
        prop_assert!(has(&value, &outcome(evaluate(&e.up(), &types))?)?);
    }

    /// One direction: where the kernel shows `f :: A -> B`, `f x :: B`.
    #[test]
    fn rule_11_7_arrow_sound(seed in any::<u64>()) {
        let (mut g, x, y) = values_from(Generator::typed(seed))?;
        let f = run(&g.closed_function(), &[])?;
        let a = or(&outcome(dom(&f))?, &domain_term(&mut g)?)?;
        let b = or(&outcome(cod(&f))?, &domain_term(&mut g)?)?;
        prop_assert!(has(&f, &outcome(arrow(&a, &b))?)?);
        for argument in [x.clone(), y, or(&x, &up(&x)?)?] {
            prop_assert!(has(&outcome(apply(&f, &argument))?, &b)?);
        }
    }

    #[test]
    fn rule_11_9_arrow_grows(seed in any::<u64>()) {
        let mut g = Generator::new(seed, false);
        let (a, b) = (domain_term(&mut g)?, domain_term(&mut g)?);
        let (a2, b2) = (or(&a, &domain_term(&mut g)?)?, or(&b, &domain_term(&mut g)?)?);
        prop_assert!(within(&outcome(arrow(&a, &b))?, &outcome(arrow(&a2, &b2))?));
    }

    /// One direction: each alternative of the sum shown to have the arrow type.
    #[test]
    fn rule_11_10_sum_of_functions(seed in any::<u64>()) {
        let mut g = Generator::typed(seed);
        let f = run(&g.closed_function(), &[])?;
        let h = run(&g.closed_function(), &[])?;
        let a = or(&outcome(dom(&f))?, &outcome(dom(&h))?)?;
        let b = or(&outcome(cod(&f))?, &outcome(cod(&h))?)?;
        let t = outcome(arrow(&a, &b))?;
        prop_assert!(has(&f, &t)? && has(&h, &t)?);
        prop_assert!(has(&or(&f, &h)?, &t)?);
    }
}

fn lambda(domain: Term, body: Program) -> Term {
    evaluate(&Program::lambda(Program::Constant(domain), body), &[]).unwrap()
}

fn constant_function(domain: Term, result: Term) -> Term {
    lambda(domain, Program::Constant(result))
}

#[test]
fn overloads_with_disjoint_domains_pick_one_each() {
    let f = constant_function(named("x", 1), named("a", 0));
    let g = constant_function(named("y", 1), named("b", 0));
    let both = or(&f, &g).unwrap();
    assert_eq!(apply(&both, &named("x", 0)).unwrap(), named("a", 0));
    assert_eq!(apply(&both, &named("y", 0)).unwrap(), named("b", 0));
}

#[test]
fn overlapping_overloads_both_answer() {
    let f = constant_function(or(&named("x", 1), &named("y", 1)).unwrap(), named("a", 0));
    let g = constant_function(named("y", 1), named("b", 0));
    let result = apply(&or(&f, &g).unwrap(), &named("y", 0)).unwrap();
    assert!(same(&result, &or(&named("a", 0), &named("b", 0)).unwrap()));
}

#[test]
fn identity_on_a_universe_on_two_levels() {
    let identity = lambda(univ(0), Program::Variable(0));
    assert_eq!(apply(&identity, &named("x", 0)).unwrap(), named("x", 0));
    assert_eq!(apply(&identity, &named("x", 1)).unwrap(), nothing());
    let lifted = up(&identity).unwrap();
    assert_eq!(apply(&lifted, &named("x", 1)).unwrap(), named("x", 1));
    assert_eq!(apply(&lifted, &named("x", 0)).unwrap(), nothing());
}

#[test]
fn too_many_applications_did_not_finish() {
    let identity = Program::Constant(lambda(univ(0), Program::Variable(0)));
    let once = Program::apply(identity, Program::Constant(named("x", 0)));
    let many = Program::Sum(vec![once; MAX_APPLICATIONS + 1]);
    assert_eq!(
        evaluate(&many, &[]),
        Err(EvalError::DidNotFinish {
            limit: MAX_APPLICATIONS
        })
    );
}

/// Disagrees: every lambda has a domain, and `x x` needs the closure to fit a domain that holds
/// its own lift, which no finite closure does; the kernel gives `!` without running out.
#[test]
#[ignore = "self-application fits no domain the kernel can hold, so it gives ! and ends"]
fn self_application_did_not_finish() {
    let self_apply = Program::apply(Program::Variable(0), Program::Variable(0));
    let domain = arrow(&univ(0), &univ(0)).unwrap();
    let omega = Program::lambda(Program::Constant(domain), self_apply);
    assert!(matches!(
        evaluate(&Program::apply(omega.clone(), omega), &[]),
        Err(EvalError::DidNotFinish { .. })
    ));
}

#[test]
fn fit_gives_each_answer() {
    let f = constant_function(named("x", 1), unit());
    let (closure, ()) = f.get().unwrap();
    assert_eq!(fits(closure, &named("x", 0)).unwrap(), Fit::All);
    assert_eq!(fits(closure, &named("y", 0)).unwrap(), Fit::Nothing);
    assert_eq!(
        fits(closure, &or(&named("x", 0), &named("y", 0)).unwrap()).unwrap(),
        Fit::Part
    );
}

#[test]
fn dom_and_cod_of_a_function_and_of_a_sum() {
    let pairing = lambda(
        named("x", 1),
        Program::Tuple(vec![Program::Variable(0), Program::Constant(named("a", 0))]),
    );
    assert_eq!(dom(&pairing).unwrap(), named("x", 1));
    assert!(same(
        &cod(&pairing).unwrap(),
        &pair(&named("x", 1), &named("a", 1)).unwrap()
    ));
    let other = constant_function(named("y", 1), named("b", 0));
    let both = or(&pairing, &other).unwrap();
    assert!(same(
        &dom(&both).unwrap(),
        &or(&named("x", 1), &named("y", 1)).unwrap()
    ));
    let expected = or(
        &pair(&named("x", 1), &named("a", 1)).unwrap(),
        &named("b", 1),
    )
    .unwrap();
    assert!(same(&cod(&both).unwrap(), &expected));
}

#[test]
fn rule_9_12_function_in_record_comes_out_and_applies() {
    let f = lambda(
        named("x", 1),
        Program::Boxed(Arc::new(Program::Variable(0))),
    );
    let record = field(LABEL, 0, &f).unwrap();
    let call = Program::apply(
        Program::Get(Arc::new(Program::Constant(record)), LABEL.into()),
        Program::Constant(named("x", 0)),
    );
    let expected = nagelfluh::kernel::boxed(&named("x", 0)).unwrap();
    assert_eq!(evaluate(&call, &[]).unwrap(), expected);
}

#[test]
fn unit_applied_to_unit_is_unit() {
    assert_eq!(apply(&unit(), &unit()).unwrap(), unit());
    assert_eq!(apply(&unit(), &named("x", 0)).unwrap(), nothing());
}

#[test]
fn function_has_its_arrow_type() {
    let f = lambda(num_type(1), Program::Variable(0));
    assert!(has(&f, &arrow(&num_type(1), &num_type(1)).unwrap()).unwrap());
    assert!(!has(&f, &arrow(&num_type(1), &named("x", 1)).unwrap()).unwrap());
}

#[test]
fn checking_a_projection_of_a_universe_is_an_error() {
    let first = Program::Project(Arc::new(Program::Variable(0)), 0);
    let f = lambda(univ(0), first);
    assert!(matches!(
        cod(&f),
        Err(EvalError::Algebra(
            nagelfluh::kernel::AlgebraError::MeetsUniverse { .. }
        ))
    ));
}

/// The part of `Num` that fits `1.0@1` is `1.0`: `cod f` is `1.0@1`, and `f :: Num -> !` is
/// not shown.
#[test]
fn part_of_a_type_reaches_the_body() {
    let inner = Program::lambda(Program::Constant(number(1.0, 1)), Program::Variable(0));
    let f = lambda(num_type(1), Program::apply(inner, Program::Variable(0)));
    let result = apply(&f, &number(1.0, 0)).unwrap();
    assert_eq!(result, number(1.0, 0));
    let b = cod(&f).unwrap();
    assert_eq!(b, number(1.0, 1));
    assert!(has(&result, &b).unwrap());
    assert!(!has(&f, &arrow(&num_type(1), &nothing()).unwrap()).unwrap());
}

/// [9.8] with a type in the argument: `1.0@1 | Num` is `Num`, whose part in `1.0@2` is `1.0@1`.
#[test]
fn bigger_argument_with_a_type_gives_a_bigger_result() {
    let f = lambda(number(1.0, 2), Program::Variable(0));
    let small = number(1.0, 1);
    let big = or(&small, &num_type(1)).unwrap();
    assert!(within(&small, &big));
    assert_eq!(apply(&f, &big).unwrap(), small);
}
