//! `iterate n f z`: `f` applied to `z`, `n` times; `iterate 0 f z` is `z`, `iterate (k + 1) f z`
//! is `iterate k f (f z)`. An atom in function position, curried over three arguments: a count,
//! a function and a state of any shape. Each alternative of the count on its own:
//!
//! - a number literal, whole and not negative: unrolled, `f` applied through the ordinary
//!   application, so a state holding unknowns gives a computed DAG; above `MAX_UNROLL` steps,
//!   or a count that is not whole or negative, is a finding and `!`;
//! - the base type `Num` (checking): the type of the state after any number of steps. When
//!   `f z` is within `z`, `z` covers every step by induction (application acts on each
//!   alternative alone, so a wider argument gives a wider value), and with `z` itself for no
//!   step it is at least as large as every run. Otherwise `z | f z` is tried once the same way,
//!   and must also fit `f` whole: a run may reach a state of either part. Then once more with
//!   every number literal of that taken to `Num`, which holds it. Still not stable, or not taken
//!   whole, is `StepWidens`, at the place of the application;
//! - a number not known yet (an unknown, a computed unknown): a loop (`looped.rs`).
//!
//! Knows application, the findings and the loop; no primitive.

use std::{
    collections::BTreeSet,
    fmt::{self, Formatter},
};

use crate::kernel::{
    alternatives::{alternatives, from_alternatives, within},
    apply::{Fit, apply_detailed},
    boxed::Boxed,
    evaluation::{EvalError, spend_application, unrolling},
    findings::{Applied, FindingKind, active, record, report_application},
    fitting::part,
    level::levels,
    lift::lift_normal_form,
    literal::{BaseType, Literal},
    looped::build_loop,
    number::{IntType, Number, int_type, num_type},
    sum::{nothing, sum},
    term::{Symbol, Term},
    tuple::tuple,
};

/// The most steps a known count unrolls: evaluation and the residual program grow with the
/// count, and this bounds both.
pub const MAX_UNROLL: usize = 1024;

/// The symbol of `iterate`; its children are the arguments it holds so far.
#[derive(PartialEq, Clone, Debug)]
pub struct Iterate;

impl Symbol for Iterate {
    type Children = Vec<Term>;

    /// `iterate (n) (f)`.
    fn display(&self, held: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("iterate")?;
        held.iter()
            .try_for_each(|argument| write!(f, " ({argument})"))
    }

    /// Without arguments it has no level and lifts to itself; with, they are lifted.
    fn lift(&self, held: &Vec<Term>) -> Option<Term> {
        (!held.is_empty()).then(|| Term::new(Iterate, held.iter().map(lift_normal_form).collect()))
    }

    fn levels(&self, held: &Vec<Term>, into: &mut BTreeSet<u32>) {
        for argument in held {
            into.extend(levels(argument));
        }
    }
}

/// `iterate`, holding no argument.
pub fn iterate() -> Term {
    Term::new(Iterate, Vec::new())
}

/// `iterate` holding `held` applied to `argument`: its first argument (the count) must fit `Int`;
/// the function and state are taken whole.
pub(in crate::kernel) fn apply_iterate(
    held: &[Term],
    argument: &Term,
) -> Result<Applied, EvalError> {
    spend_application()?;
    if held.is_empty() {
        let mut taken = Vec::new();
        let mut exact = true;
        for word in alternatives(argument) {
            let word_term = from_alternatives(vec![word.clone()]);
            let mut found = BTreeSet::new();
            word.iter().for_each(|atom| atom.levels(&mut found));
            let level = found.first().copied().unwrap_or(0);
            let fitting = part(&word_term, &int_type(level + 1))?;
            exact &= fitting.exact;
            taken.push(fitting.term);
        }
        let count = sum(&taken)?;
        let value = if count == nothing() {
            nothing()
        } else {
            Term::new(Iterate, vec![count.clone()])
        };
        return Ok(Applied::taking(value, count, exact));
    }
    let mut arguments = held.to_vec();
    arguments.push(argument.clone());
    let value = match arguments.as_slice() {
        [count, function, state] => {
            let values = alternatives(count)
                .iter()
                .map(|word| on_count(word, function, state))
                .collect::<Result<Vec<_>, _>>()?;
            sum(&values)?
        }
        _ => Term::new(Iterate, arguments),
    };
    Ok(Applied::taking(value, argument.clone(), true))
}

/// The three behaviours, by what one alternative of the count is.
fn on_count(count: &[Term], function: &Term, state: &Term) -> Result<Term, EvalError> {
    let [atom] = count else {
        record(FindingKind::CountNotANumber);
        return Ok(nothing());
    };
    if let Some((literal, ())) = atom.get::<Literal<Number>>() {
        return unroll(literal.value.0, function, state);
    }
    if atom.get::<IntType>().is_some() || atom.get::<BaseType<Number>>().is_some() {
        return stable_type(function, state);
    }
    let lifted = atom.lift_atom();
    if lifted.get::<IntType>().is_some() || lifted.get::<BaseType<Number>>().is_some() {
        return build_loop(atom, function, state);
    }
    record(FindingKind::CountNotANumber);
    Ok(nothing())
}

/// `function` applied `count` times.
fn unroll(count: f64, function: &Term, state: &Term) -> Result<Term, EvalError> {
    let Some(steps) = steps_of(count) else {
        record(FindingKind::CountNotWhole);
        return Ok(nothing());
    };
    if steps > MAX_UNROLL {
        record(FindingKind::TooManySteps { limit: MAX_UNROLL });
        return Ok(nothing());
    }
    unrolling(|| (0..steps).try_fold(state.clone(), |state, _| step(function, &state)))
}

/// The number of steps a count stands for: a whole number, not negative.
pub(in crate::kernel) fn steps_of(count: f64) -> Option<usize> {
    (count >= 0.0 && count.fract() == 0.0 && count <= usize::MAX as f64).then_some(count as usize)
}

/// The type of the state after any number of steps (see the module's comment).
fn stable_type(function: &Term, state: &Term) -> Result<Term, EvalError> {
    let (once, _) = step_fitting(function, state)?;
    if within(&once, state) {
        return Ok(state.clone());
    }
    let widened = sum(&[state.clone(), once])?;
    let (again, fit) = step_fitting(function, &widened)?;
    if fit == Fit::All && within(&again, &widened) {
        return Ok(widened);
    }
    let general = generalised(&widened)?;
    let (last, fit) = step_fitting(function, &general)?;
    if fit == Fit::All && within(&last, &general) {
        return Ok(general);
    }
    record(FindingKind::StepWidens);
    Ok(sum(&[general, last])?)
}

/// `state` with every number literal taken to its base type, inside boxes too: a counter that
/// starts at a literal is stable only as `Num`.
fn generalised(state: &Term) -> Result<Term, EvalError> {
    let words = alternatives(state)
        .iter()
        .map(|word| tuple(&generalised_atoms(word)))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(sum(&words)?)
}

fn generalised_atoms(atoms: &[Term]) -> Vec<Term> {
    atoms
        .iter()
        .map(|atom| {
            if let Some((literal, ())) = atom.get::<Literal<Number>>() {
                return num_type(literal.level);
            }
            match atom.get::<Boxed>() {
                Some((Boxed, inside)) => Term::new(Boxed, generalised_atoms(inside)),
                None => atom.clone(),
            }
        })
        .collect()
}

/// One step: `function state`, reported at the current place when recording.
pub(in crate::kernel) fn step(function: &Term, state: &Term) -> Result<Term, EvalError> {
    Ok(step_fitting(function, state)?.0)
}

/// One step and how much of the state the function took.
fn step_fitting(function: &Term, state: &Term) -> Result<(Term, Fit), EvalError> {
    let recording = active();
    let applied = apply_detailed(function, state, recording)?;
    if recording {
        report_application(function, state, &applied);
    }
    let fit = applied.fit(state);
    Ok((applied.value, fit))
}
