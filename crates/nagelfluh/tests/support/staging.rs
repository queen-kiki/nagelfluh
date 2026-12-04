//! Programs with givens for the properties of staging: a generated program, the types of its
//! givens, unknowns of those types, values of them, and which value fills which unknown.

use nagelfluh::kernel::{
    Identities, Program, Term, Unknown, alternatives, boxed, field, named, num_type, number, text,
    text_type, tuple, unknowns,
};

use super::generate::{Generator, LABEL, Seed, n, pair};

/// Nesting of generated programs.
const DEPTH: u32 = 3;
/// Givens of a generated program.
const GIVENS: usize = 2;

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

pub struct Case {
    pub program: Program,
    pub types: Vec<Term>,
    pub unknowns: Vec<Term>,
    pub values: Vec<Term>,
    pub filling: Vec<(u64, Term)>,
}

pub fn case(seed: u64, builtins: &[(Term, usize)]) -> Case {
    let mut generator = Generator::with_builtins(seed, builtins.to_vec());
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
