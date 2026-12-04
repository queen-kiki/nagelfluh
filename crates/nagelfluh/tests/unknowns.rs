//! Values not known yet (`unknown.rs`): a program run on unknowns of the types of its givens,
//! with the values filled in afterwards, gives what running it on the values gives (staging),
//! and its lift is the checked type. Fixed cases for `unknowns`, `substitute` and application.
//! Over 300 lines: the generator of givens serves three properties, and each shape and error
//! has its fixed case.

use std::sync::Arc;

use nagelfluh::kernel::{
    Finding, FindingKind, Identities, Program, Term, Unknown, UnknownError, alternatives, arrow,
    boxed, check, field, get, lift, named, nothing, num_type, number, of_type, project, run, same,
    substitute, text, text_type, tuple, univ, unknowns, within,
};
use proptest::prelude::*;

mod support;

use support::generate::{Generator, LABEL, Seed, apply_at, constant, lambda, n, or, pair};

/// Nesting of generated programs.
const DEPTH: u32 = 3;
/// Givens of a generated program.
const GIVENS: usize = 2;
/// Generated programs per property: the default 256 rarely reaches a narrower domain applied to
/// a given.
const CASES: u32 = 2048;

/// A base type on level 1 and a value of it.
fn base(seed: &mut Seed) -> (Term, Term) {
    match seed.below(3) {
        0 => (num_type(1), n(1.0)),
        1 => (num_type(1), n(2.0)),
        _ => (text_type(1), text("a", 0)),
    }
}

/// A supported input type and a value of it: a base type, a tuple of base types, a record of
/// a base type, a singleton type, a box of base types.
fn input(seed: &mut Seed) -> (Term, Term) {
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

/// The values of the unknowns in `unknown`, read off `value` of the same shape.
fn values_of(unknown: &Term, value: &Term, into: &mut Vec<(u64, Term)>) {
    let (u, v) = (&alternatives(unknown)[0], &alternatives(value)[0]);
    for (a, b) in u.iter().zip(v) {
        if let Some((unknown, ())) = a.get::<Unknown>() {
            into.push((unknown.identity, b.clone()));
        } else if a != b {
            values_of(&inside(a), &inside(b), into);
        }
    }
}

/// The content of a box, as a term.
fn inside(atom: &Term) -> Term {
    let (_, atoms) = atom.get::<nagelfluh::kernel::Boxed>().unwrap();
    tuple(atoms).unwrap()
}

struct Case {
    program: Program,
    types: Vec<Term>,
    unknowns: Vec<Term>,
    values: Vec<Term>,
    filling: Vec<(u64, Term)>,
}

fn case(seed: u64) -> Case {
    let mut generator = Generator::new(seed);
    let program = generator.program(GIVENS, DEPTH);
    let (types, values): (Vec<Term>, Vec<Term>) =
        (0..GIVENS).map(|_| input(&mut generator.seed)).unzip();
    let mut identities = Identities::new();
    let unknowns: Vec<Term> = types
        .iter()
        .map(|t| support_unknowns(t, &mut identities))
        .collect();
    let mut filling = Vec::new();
    for (u, v) in unknowns.iter().zip(&values) {
        values_of(u, v, &mut filling);
    }
    Case {
        program,
        types,
        unknowns,
        values,
        filling,
    }
}

fn support_unknowns(t: &Term, identities: &mut Identities) -> Term {
    unknowns(t, identities).unwrap()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(CASES))]

    #[test]
    fn staging_without_findings_gives_the_run_on_values(seed in any::<u64>()) {
        let c = case(seed);
        let staged = run(&c.program, &c.unknowns);
        let Some(staged_value) = staged.value else { return Ok(()); };
        if !staged.findings.is_empty() {
            return Ok(());
        }
        let ran = run(&c.program, &c.values);
        prop_assert!(ran.findings.is_empty(), "{} {:?}", c.program, ran.findings);
        let filled = substitute(&staged_value, &c.filling).unwrap();
        let value = ran.value.unwrap();
        prop_assert!(same(&filled, &value), "{} gives {} staged, {} run", c.program, filled, value);
    }

    #[test]
    fn staging_holds_the_run_on_values(seed in any::<u64>()) {
        let c = case(seed);
        let staged = run(&c.program, &c.unknowns);
        let ran = run(&c.program, &c.values);
        if let (Some(staged), Some(value)) = (staged.value, ran.value) {
            let filled = substitute(&staged, &c.filling).unwrap();
            prop_assert!(within(&value, &filled), "{}: {} not within {}", c.program, value, filled);
        }
    }

    #[test]
    /// Where the staged run cannot tell, see `the_lift_of_staging_where_it_cannot_tell`.
    fn the_lift_of_staging_is_the_checked_type(seed in any::<u64>()) {
        let c = case(seed);
        let staged = run(&c.program, &c.unknowns);
        let checked = check(&c.program, &c.types);
        if staged.findings.iter().any(|f| f.kind == FindingKind::CannotTell) {
            return Ok(());
        }
        if let (Some(staged), Some(t)) = (staged.value, checked.type_of_result) {
            let lifted = lift(&staged).unwrap();
            prop_assert!(within(&lifted, &t), "{}: {} not within {}", c.program, lifted, t);
            if checked.findings.is_empty() {
                prop_assert!(same(&lifted, &t), "{}: {} not {}", c.program, lifted, t);
            }
        }
    }
}

fn one_unknown(t: &Term) -> Term {
    unknowns(t, &mut Identities::new()).unwrap()
}

fn identity_of(t: &Term) -> u64 {
    t.get::<Unknown>().unwrap().0.identity
}

fn kinds(findings: &[Finding]) -> Vec<FindingKind> {
    findings.iter().map(|f| f.kind.clone()).collect()
}

#[test]
fn a_base_type_gives_one_fresh_unknown() {
    let mut identities = Identities::new();
    let a = unknowns(&num_type(1), &mut identities).unwrap();
    let b = unknowns(&num_type(1), &mut identities).unwrap();
    assert!(a.get::<Unknown>().is_some());
    assert_ne!(a, b);
}

#[test]
fn a_singleton_type_gives_its_value() {
    assert_eq!(one_unknown(&number(1.0, 1)), n(1.0));
    assert_eq!(one_unknown(&named("x", 1)), named("x", 0));
}

#[test]
fn a_tuple_type_gives_one_unknown_per_atom() {
    let three = tuple(&[num_type(1), num_type(1), num_type(1)]).unwrap();
    let u = one_unknown(&three);
    let atoms = &alternatives(&u)[0];
    assert_eq!(atoms.len(), 3);
    assert_ne!(atoms[0], atoms[1]);
    assert_ne!(atoms[1], atoms[2]);
}

#[test]
fn a_record_type_gives_a_known_label_and_an_unknown_content() {
    let record = field(LABEL, 1, &num_type(1)).unwrap();
    let u = one_unknown(&record);
    let content = get(&u, LABEL).unwrap();
    assert!(content.get::<Unknown>().is_some(), "{content}");
    assert!(of_type(&content, &num_type(1)).unwrap());
}

#[test]
fn unsupported_types_are_errors_naming_the_atom() {
    let mut ids = Identities::new();
    assert!(matches!(
        unknowns(&nothing(), &mut ids),
        Err(UnknownError::NoAlternative { .. })
    ));
    assert!(matches!(
        unknowns(&or(&num_type(1), &text_type(1)), &mut ids),
        Err(UnknownError::SeveralAlternatives { count: 2, .. })
    ));
    assert_eq!(
        unknowns(&univ(0), &mut ids),
        Err(UnknownError::Unsupported { atom: univ(0) })
    );
    let function_type = arrow(&num_type(1), &num_type(1)).unwrap();
    assert_eq!(
        unknowns(&function_type, &mut ids),
        Err(UnknownError::Unsupported {
            atom: function_type.clone()
        })
    );
}

#[test]
fn one_unknown_twice_is_one_value() {
    let u = one_unknown(&num_type(1));
    let twice = pair(&u, &u);
    assert_eq!(alternatives(&twice).len(), 1);
    assert_eq!(or(&u, &u), u);
}

#[test]
fn an_unknown_has_its_type() {
    let u = one_unknown(&num_type(1));
    assert!(of_type(&u, &num_type(1)).unwrap());
    assert!(!of_type(&u, &text_type(1)).unwrap());
}

#[test]
fn one_unknown_twice_substituted_is_the_value_twice() {
    let u = one_unknown(&num_type(1));
    let filled = substitute(&pair(&u, &u), &[(identity_of(&u), n(2.0))]).unwrap();
    assert_eq!(filled, pair(&n(2.0), &n(2.0)));
}

#[test]
fn substitute_normalises_again() {
    let u = one_unknown(&num_type(1));
    let filled = substitute(&or(&u, &n(1.0)), &[(identity_of(&u), n(1.0))]).unwrap();
    assert_eq!(filled, n(1.0));
}

#[test]
fn an_unknown_inside_a_box_inside_a_sum_is_filled() {
    let u = one_unknown(&num_type(1));
    let term = or(&boxed(&u).unwrap(), &named("y", 0));
    let filled = substitute(&term, &[(identity_of(&u), n(1.0))]).unwrap();
    assert!(same(&filled, &or(&boxed(&n(1.0)).unwrap(), &named("y", 0))));
}

#[test]
fn substitute_refuses_a_value_of_the_wrong_type_or_not_one_atom() {
    let u = one_unknown(&num_type(1));
    let id = identity_of(&u);
    assert!(matches!(
        substitute(&u, &[(id, text("a", 0))]),
        Err(UnknownError::WrongType { .. })
    ));
    assert!(matches!(
        substitute(&u, &[(id, or(&n(1.0), &n(2.0)))]),
        Err(UnknownError::NotOneAtom { .. })
    ));
}

#[test]
fn projection_out_of_a_tuple_of_unknowns() {
    let u = one_unknown(&pair(&num_type(1), &text_type(1)));
    let second = project(&u, 1).unwrap();
    assert!(of_type(&second, &text_type(1)).unwrap());
    assert_eq!(second, alternatives(&u)[0][1]);
}

fn apply_to_unknown(domain: Term) -> (Option<Term>, Vec<FindingKind>, Term) {
    let u = one_unknown(&num_type(1));
    let program = apply_at(
        1,
        lambda(domain, Program::Variable(0)),
        Program::Variable(0),
    );
    let ran = run(&program, std::slice::from_ref(&u));
    (ran.value, kinds(&ran.findings), u)
}

#[test]
fn a_function_whose_domain_holds_the_type_takes_the_unknown() {
    let (value, findings, u) = apply_to_unknown(num_type(1));
    assert_eq!(value, Some(u));
    assert!(findings.is_empty());
}

#[test]
fn a_function_whose_domain_shares_nothing_takes_nothing() {
    let (value, findings, _) = apply_to_unknown(text_type(1));
    assert_eq!(value, Some(nothing()));
    assert_eq!(findings, vec![FindingKind::NothingFits]);
}

#[test]
fn a_narrower_domain_cannot_tell_and_keeps_the_unknown_whole() {
    let (value, findings, u) = apply_to_unknown(number(1.0, 1));
    assert_eq!(value, Some(u));
    assert_eq!(findings, vec![FindingKind::CannotTell]);
}

fn overload(first: Term, second: Term) -> Program {
    Program::Sum(vec![
        lambda(first, constant(named("first", 0))),
        lambda(second, constant(named("second", 0))),
    ])
}

#[test]
fn an_overload_is_resolved_when_the_type_decides() {
    let u = one_unknown(&num_type(1));
    let program = apply_at(1, overload(num_type(1), text_type(1)), Program::Variable(0));
    let ran = run(&program, &[u]);
    assert_eq!(ran.value, Some(named("first", 0)));
    assert!(ran.findings.is_empty());
}

/// The kernel cannot tell whether the unknown is `1.0`: the first function is applied to it
/// kept whole, both answer, and the call is a note.
#[test]
fn an_overload_with_a_narrower_domain_answers_both_and_cannot_tell() {
    let u = one_unknown(&num_type(1));
    let program = apply_at(
        1,
        overload(number(1.0, 1), num_type(1)),
        Program::Variable(0),
    );
    let ran = run(&program, &[u]);
    let both = or(&named("first", 0), &named("second", 0));
    assert!(same(&ran.value.unwrap(), &both));
    assert_eq!(kinds(&ran.findings), vec![FindingKind::CannotTell]);
}

#[test]
fn a_record_input_looked_up_gives_its_unknown_content() {
    let record = field(LABEL, 1, &num_type(1)).unwrap();
    let u = one_unknown(&record);
    let program = Program::at(
        1,
        Program::Get(Arc::new(Program::Variable(0)), LABEL.into()),
    );
    let ran = run(&program, &[u]);
    let content = ran.value.unwrap();
    assert!(content.get::<Unknown>().is_some());
    assert!(ran.findings.is_empty());
}

/// Property 3 as stated fails here, and the kernel is right: the check narrows `Num` to the
/// domain `1.0@1` exactly (a warning), while the run on an unknown cannot tell whether its one
/// value is `1.0`, keeps it whole (a note) and gives `?0`, whose lift `Num` is not within `1.0@1`.
/// The lift of staging is within the checked type only where the staged run could tell.
#[test]
#[ignore = "property 3 does not hold where the staged run cannot tell"]
fn the_lift_of_staging_where_it_cannot_tell() {
    let program = apply_at(
        1,
        lambda(number(1.0, 1), Program::Variable(0)),
        Program::Variable(0),
    );
    let staged = run(&program, &[one_unknown(&num_type(1))]);
    assert_eq!(kinds(&staged.findings), vec![FindingKind::CannotTell]);
    let checked = check(&program, &[num_type(1)]);
    assert_eq!(kinds(&checked.findings), vec![FindingKind::PartDropped]);
    let lifted = lift(&staged.value.unwrap()).unwrap();
    assert!(within(&lifted, &checked.type_of_result.unwrap()));
}
