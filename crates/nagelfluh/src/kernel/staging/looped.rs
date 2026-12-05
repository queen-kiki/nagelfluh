//! A loop: `iterate n f z` with a count not known yet. The kernel cannot unroll it; its value is
//! `z` with each number replaced by a `LoopOutput`, "number k of the state after the loop". The
//! state is made of numbers through boxes and labels only. To build a loop the kernel makes a
//! fresh unknown per number of the state, applies `f` once to the state made of them, and keeps
//! the count, the initial state, that body and the fresh unknowns as the children of every
//! output. Outputs are interned (`intern.rs`); the body's address names the loop for lowering.
//! `substitute` on an output whose count became a known whole number unrolls the body.
//!
//! The fresh unknowns' identities come from a counter of the kernel's own, above those any
//! `Identities` hands out in practice, so they never meet the identities of a program's inputs.
//!
//! Knows unknowns, boxes, labels and numbers; no primitive.

use std::{
    collections::BTreeSet,
    fmt::{self, Formatter},
    sync::atomic::{AtomicU64, Ordering},
};

use crate::kernel::{
    alternatives::alternatives,
    boxed::Boxed,
    evaluation::EvalError,
    findings::{FindingKind, record},
    fitting::AtomPart,
    iterate::{MAX_UNROLL, step, steps_of},
    level::levels,
    literal::{BaseType, Literal},
    named::Named,
    number::{IntType, Number, num_type},
    sum::nothing,
    term::{Symbol, Term},
    tuple::tuple,
    unknown::{Unknown, UnknownError, part_of_one_value, substitute},
};

/// The first identity of a loop's state unknown.
const FIRST_STATE_IDENTITY: u64 = 1 << 62;

static NEXT_STATE_IDENTITY: AtomicU64 = AtomicU64::new(FIRST_STATE_IDENTITY);

/// The symbol of number `component` of a loop's final state, on `level`. Children: the count,
/// the initial state, the body (the state after one step from the fresh unknowns) and the tuple
/// of the fresh unknowns.
#[derive(PartialEq, Clone, Debug)]
pub struct LoopOutput {
    pub component: usize,
    pub level: u32,
}

/// What a loop is made of, read off one of its outputs.
pub struct LoopParts {
    pub count: Term,
    /// The numbers of the initial state, in order.
    pub initial: Vec<Term>,
    /// The numbers of the state after one step from `state`, in order.
    pub next: Vec<Term>,
    /// The identities of the fresh unknowns standing for the state in `next`.
    pub state: Vec<u64>,
    /// The body, whose address names the loop while it is alive.
    pub body: Term,
}

impl LoopOutput {
    /// The parts of the loop this output belongs to.
    pub fn parts(children: &[Term; 4]) -> LoopParts {
        let [count, initial, body, state] = children;
        LoopParts {
            count: count.clone(),
            initial: numbers_of(initial).unwrap_or_default(),
            next: numbers_of(body).unwrap_or_default(),
            state: identities_of(state),
            body: body.clone(),
        }
    }

    /// This output again on substituted children: computed when the count is known.
    pub(in crate::kernel) fn rebuild(&self, children: [Term; 4]) -> Result<Term, UnknownError> {
        let [count, initial, body, state] = &children;
        let known = alternatives(count).first().and_then(|word| {
            word.first()?
                .get::<Literal<Number>>()
                .map(|(l, ())| l.value.0)
        });
        let Some(count) = known else {
            return Ok(Term::new(self.clone(), children));
        };
        let unrolled = match steps_of(count).filter(|&steps| steps <= MAX_UNROLL) {
            Some(steps) => unroll(steps, initial, body, state)?,
            None => return Ok(nothing()),
        };
        Ok(unrolled
            .get(self.component)
            .cloned()
            .unwrap_or_else(nothing))
    }
}

impl Symbol for LoopOutput {
    type Children = [Term; 4];

    const INTERNED: bool = true;

    /// `loop.k(count; initial; body)`.
    fn display(&self, children: &[Term; 4], f: &mut Formatter<'_>) -> fmt::Result {
        let [count, initial, body, _] = children;
        write!(f, "loop.{}({count}; {initial}; {body})", self.component)
    }

    /// `Num` one level up.
    fn lift(&self, _: &[Term; 4]) -> Option<Term> {
        Some(num_type(self.level + 1))
    }

    fn on_level(&self, _: &[Term; 4], level: u32) -> bool {
        level == self.level
    }

    fn levels(&self, _: &[Term; 4], into: &mut BTreeSet<u32>) {
        into.insert(self.level);
    }

    fn part_within(&self, children: &[Term; 4], domain: &Term) -> AtomPart {
        let this = Term::new(self.clone(), children.clone());
        part_of_one_value(&this, &num_type(self.level + 1), domain)
    }
}

/// The numbers of `initial` after `steps` steps of `body` over the unknowns `state`.
fn unroll(
    steps: usize,
    initial: &Term,
    body: &Term,
    state: &Term,
) -> Result<Vec<Term>, UnknownError> {
    let identities = identities_of(state);
    let mut numbers = numbers_of(initial).unwrap_or_default();
    for _ in 0..steps {
        let values: Vec<(u64, Term)> = identities.iter().copied().zip(numbers).collect();
        numbers = numbers_of(&substitute(body, &values)?).unwrap_or_default();
    }
    Ok(numbers)
}

/// The identities of the unknowns in the tuple `state`.
fn identities_of(state: &Term) -> Vec<u64> {
    let identity = |atom: &Term| atom.get::<Unknown>().map(|(u, ())| u.identity);
    alternatives(state)
        .iter()
        .flatten()
        .filter_map(identity)
        .collect()
}

/// `iterate count function state` with `count` not known yet: the loop's outputs in the shape of
/// `state`; `!` and a finding when the state is not numbers or a step changes its shape.
pub(in crate::kernel) fn build_loop(
    count: &Term,
    function: &Term,
    state: &Term,
) -> Result<Term, EvalError> {
    let Some(numbers) = numbers_of(state) else {
        record(FindingKind::LoopStateNotNumbers);
        return Ok(nothing());
    };
    let fresh: Vec<Term> = numbers.iter().map(fresh_unknown).collect();
    let stand_in = in_shape(state, &mut fresh.iter().cloned())?;
    let body = step(function, &stand_in)?;
    let same_shape = numbers_of(&body).is_some_and(|next| next.len() == fresh.len())
        && in_shape(&body, &mut fresh.iter().cloned())? == stand_in;
    if !same_shape {
        record(FindingKind::LoopShapeChanges);
        return Ok(nothing());
    }
    let unknowns = tuple(&fresh)?;
    let mut outputs = numbers.iter().enumerate().map(|(component, number)| {
        let output = LoopOutput {
            component,
            level: level_of(number),
        };
        let children = [count.clone(), state.clone(), body.clone(), unknowns.clone()];
        Term::new(output, children)
    });
    in_shape(state, &mut outputs)
}

pub(in crate::kernel) fn level_of(number: &Term) -> u32 {
    levels(number).first().copied().unwrap_or(0)
}

fn fresh_unknown(number: &Term) -> Term {
    fresh_number(level_of(number))
}

/// A fresh unknown number on `level`, with an identity of the kernel's own counter.
pub(in crate::kernel) fn fresh_number(level: u32) -> Term {
    let unknown = Unknown {
        identity: NEXT_STATE_IDENTITY.fetch_add(1, Ordering::Relaxed),
        type_atom: num_type(level + 1),
    };
    Term::new(unknown, ())
}

/// Whether an atom is one number: a literal, or a value not known yet of `Num` or `Int`.
pub(in crate::kernel) fn is_number(atom: &Term) -> bool {
    let lifted = atom.lift_atom();
    atom.get::<Literal<Number>>().is_some()
        || lifted.get::<BaseType<Number>>().is_some()
        || lifted.get::<IntType>().is_some()
}

/// The numbers of a state of one alternative, through boxes and past labels, in order; `None`
/// when it holds anything else.
pub fn numbers_of(state: &Term) -> Option<Vec<Term>> {
    let [word] = alternatives(state).try_into().ok()?;
    let mut numbers = Vec::new();
    collect(&word, &mut numbers).then_some(numbers)
}

fn collect(atoms: &[Term], into: &mut Vec<Term>) -> bool {
    atoms.iter().all(|atom| {
        if is_number(atom) {
            into.push(atom.clone());
            return true;
        }
        if let Some((Boxed, inside)) = atom.get::<Boxed>() {
            return collect(inside, into);
        }
        atom.get::<Named>().is_some()
    })
}

/// `state` with its numbers replaced, in order, by `numbers`; a state of one alternative made
/// of numbers, boxes and labels.
fn in_shape(state: &Term, numbers: &mut dyn Iterator<Item = Term>) -> Result<Term, EvalError> {
    let word = alternatives(state).remove(0);
    Ok(tuple(&replaced(&word, numbers))?)
}

fn replaced(atoms: &[Term], numbers: &mut dyn Iterator<Item = Term>) -> Vec<Term> {
    atoms
        .iter()
        .map(|atom| {
            if is_number(atom) {
                return numbers.next().unwrap_or_else(nothing);
            }
            match atom.get::<Boxed>() {
                Some((Boxed, inside)) => Term::new(Boxed, replaced(inside, numbers)),
                None => atom.clone(),
            }
        })
        .collect()
}
