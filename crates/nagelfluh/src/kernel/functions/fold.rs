//! Structural `fold` (catamorphism over nested boxes) and Peano natural box-chains `nat`.
//!
//! `fold f x` folds every alternative of `x` bottom-up: leaves stay as themselves, and each box
//! `{w}` folds `w` first and applies `f` to the result (`ReducedCore.lean`). On a recursive
//! `NatTree` type (produced by `nat Int` during checking), `fold` runs the 3-step widening fixed
//! point (`fold_NatTree_sound`).

use std::{
    collections::BTreeSet,
    fmt::{self, Formatter},
};

use crate::kernel::{
    alternatives::{alternatives, from_alternatives, within},
    apply::{Fit, apply_detailed},
    boxed::{Boxed, boxed},
    evaluation::{EvalError, spend_application, unrolling},
    findings::{Applied, FindingKind, active, record, report_application},
    fitting::part,
    level::levels,
    lift::{lift_normal_form, lower_normal_form},
    literal::{BaseType, Literal},
    named::{Named, named},
    number::{IntType, Number, int_type, num_type},
    sum::{nothing, sum},
    term::{Symbol, Term},
    tuple::tuple,
};

/// The most Peano steps `nat` builds into a box-chain.
pub const MAX_UNROLL: usize = 1024;

const ZERO_TAG: &str = "z";
const SUCC_TAG: &str = "s";

fn steps_of(count: f64) -> Option<usize> {
    (count >= 0.0 && count.fract() == 0.0 && count <= usize::MAX as f64).then_some(count as usize)
}

/// The symbol of `fold`; its children are the arguments it holds so far (0 or 1).
#[derive(PartialEq, Clone, Debug)]
pub struct Fold;

impl Symbol for Fold {
    type Children = Vec<Term>;

    fn display(&self, held: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("fold")?;
        held.iter()
            .try_for_each(|argument| write!(f, " ({argument})"))
    }

    fn lift(&self, held: &Vec<Term>) -> Option<Term> {
        (!held.is_empty()).then(|| Term::new(Fold, held.iter().map(lift_normal_form).collect()))
    }

    fn lower(&self, held: &Vec<Term>) -> Option<Term> {
        let lowered: Option<Vec<Term>> = held.iter().map(lower_normal_form).collect();
        Some(Term::new(Fold, lowered?))
    }

    fn levels(&self, held: &Vec<Term>, into: &mut BTreeSet<u32>) {
        for argument in held {
            into.extend(levels(argument));
        }
    }
}

/// `fold`, holding no argument.
pub fn fold_fn() -> Term {
    Term::new(Fold, Vec::new())
}

/// The symbol of `nat`, mapping a whole number `k` to a depth-`k` Peano box-chain `{#s, ... {#z}}`,
/// and `Int@L` to `NatTree@L`.
#[derive(PartialEq, Clone, Debug)]
pub struct Nat;

impl Symbol for Nat {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("nat")
    }
}

/// `nat`, as a function atom.
pub fn nat_fn() -> Term {
    Term::new(Nat, ())
}

/// The recursive type `μX. {#z@level} | {#s@level, X}` of Peano box-chains on `level`.
#[derive(PartialEq, Clone, Debug)]
pub struct NatTree {
    pub level: u32,
}

impl Symbol for NatTree {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("NatTree")?;
        if self.level != 1 {
            write!(f, "@{}", self.level)?;
        }
        Ok(())
    }

    fn lift(&self, _: &()) -> Option<Term> {
        Some(nat_tree(self.level + 1))
    }

    fn lower(&self, _: &()) -> Option<Term> {
        Some(nat_tree(self.level.checked_sub(1)?))
    }

    fn on_level(&self, _: &(), level: u32) -> bool {
        self.level == level
    }

    fn levels(&self, _: &(), into: &mut BTreeSet<u32>) {
        into.insert(self.level);
    }

    fn holds(&self, _: &(), other: &Term) -> bool {
        is_nat_box(other, self.level)
    }
}

pub fn nat_tree(level: u32) -> Term {
    Term::new(NatTree { level }, ())
}

fn is_nat_box(term: &Term, level: u32) -> bool {
    let Some((Boxed, inside)) = term.get::<Boxed>() else {
        return false;
    };
    match inside.as_slice() {
        [tag] => tag
            .get::<Named>()
            .is_some_and(|(n, ())| &*n.name == ZERO_TAG && n.level == level),
        [tag, rest] => {
            tag.get::<Named>()
                .is_some_and(|(n, ())| &*n.name == SUCC_TAG && n.level == level)
                && is_nat_box(rest, level)
        }
        _ => false,
    }
}

/// `fold` holding `held` applied to `argument`.
pub(in crate::kernel) fn apply_fold(held: &[Term], argument: &Term) -> Result<Applied, EvalError> {
    spend_application()?;
    let value = match held {
        [] => Term::new(Fold, vec![argument.clone()]),
        [function] => fold(function, argument)?,
        _ => nothing(),
    };
    Ok(Applied::taking(value, argument.clone(), true))
}

/// `fold function term`: structural bottom-up box-catamorphism.
pub fn fold(function: &Term, term: &Term) -> Result<Term, EvalError> {
    unrolling(|| {
        let mut results = Vec::new();
        for word in alternatives(term) {
            results.push(fold_word(function, &word)?);
        }
        Ok(sum(&results)?)
    })
}

fn fold_word(function: &Term, word: &[Term]) -> Result<Term, EvalError> {
    let mut parts = Vec::with_capacity(word.len());
    for atom in word {
        if let Some((Boxed, inside)) = atom.get::<Boxed>() {
            let folded = fold_word(function, inside)?;
            parts.push(step_fold(function, &folded)?.0);
        } else if let Some((tree, ())) = atom.get::<NatTree>() {
            parts.push(fold_nat_tree(function, tree.level)?);
        } else {
            parts.push(atom.clone());
        }
    }
    Ok(tuple(&parts)?)
}

/// Fixed-point checking of `fold function NatTree@level` (`fold_NatTree_sound` in `ReducedCore.lean`).
fn fold_nat_tree(function: &Term, level: u32) -> Result<Term, EvalError> {
    let zero_arg = named(ZERO_TAG, level);
    let succ_tag = named(SUCC_TAG, level);
    let (base, _) = step_fold(function, &zero_arg)?;
    let (once, _) = step_fold(function, &tuple(&[succ_tag.clone(), base.clone()])?)?;
    if within(&once, &base) {
        return Ok(base);
    }
    let widened = sum(&[base, once])?;
    let (again, fit) = step_fold(function, &tuple(&[succ_tag.clone(), widened.clone()])?)?;
    if fit == Fit::All && within(&again, &widened) {
        return Ok(widened);
    }
    let general = generalise_numbers(&widened)?;
    let (last, fit) = step_fold(function, &tuple(&[succ_tag, general.clone()])?)?;
    if fit == Fit::All && within(&last, &general) {
        return Ok(general);
    }
    record(FindingKind::StepWidens);
    Ok(sum(&[general, last])?)
}

fn generalise_numbers(term: &Term) -> Result<Term, EvalError> {
    let words = alternatives(term)
        .iter()
        .map(|word| tuple(&generalise_atoms(word)))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(sum(&words)?)
}

fn generalise_atoms(atoms: &[Term]) -> Vec<Term> {
    atoms
        .iter()
        .map(|atom| {
            if let Some((literal, ())) = atom.get::<Literal<Number>>() {
                return num_type(literal.level);
            }
            match atom.get::<Boxed>() {
                Some((Boxed, inside)) => Term::new(Boxed, generalise_atoms(inside)),
                None => atom.clone(),
            }
        })
        .collect()
}

fn step_fold(function: &Term, argument: &Term) -> Result<(Term, Fit), EvalError> {
    let recording = active();
    let applied = apply_detailed(function, argument, recording)?;
    if recording {
        report_application(function, argument, &applied);
    }
    let fit = applied.fit(argument);
    Ok((applied.value, fit))
}

/// `nat argument`: fits each alternative against `Int@(level + 1)` and returns its Peano box-chain
/// (or `NatTree@level` on `Int`/`Num`).
pub(in crate::kernel) fn apply_nat(argument: &Term) -> Result<Applied, EvalError> {
    spend_application()?;
    let (mut values, mut taken, mut exact) = (Vec::new(), Vec::new(), true);
    for word in alternatives(argument) {
        let word_term = from_alternatives(vec![word.clone()]);
        let mut found = BTreeSet::new();
        word.iter().for_each(|atom| atom.levels(&mut found));
        let level = found.first().copied().unwrap_or(0);
        let fitting = part(&word_term, &int_type(level + 1))?;
        exact &= fitting.exact;
        for fitted in alternatives(&fitting.term) {
            values.push(nat_of_word(&fitted, level)?);
        }
        taken.push(fitting.term);
    }
    Ok(Applied::taking(sum(&values)?, sum(&taken)?, exact))
}

fn nat_of_word(word: &[Term], level: u32) -> Result<Term, EvalError> {
    let [atom] = word else {
        record(FindingKind::CountNotANumber);
        return Ok(nothing());
    };
    if let Some((literal, ())) = atom.get::<Literal<Number>>() {
        let Some(steps) = steps_of(literal.value.0) else {
            record(FindingKind::CountNotWhole);
            return Ok(nothing());
        };
        if steps > MAX_UNROLL {
            record(FindingKind::TooManySteps { limit: MAX_UNROLL });
            return Ok(nothing());
        }
        return build_nat_box(steps, literal.level);
    }
    if atom.get::<IntType>().is_some() || atom.get::<BaseType<Number>>().is_some() {
        return Ok(nat_tree(level));
    }
    record(FindingKind::CountNotANumber);
    Ok(nothing())
}

fn build_nat_box(steps: usize, level: u32) -> Result<Term, EvalError> {
    let mut current = boxed(&named(ZERO_TAG, level))?;
    let succ = named(SUCC_TAG, level);
    for _ in 0..steps {
        current = boxed(&tuple(&[succ.clone(), current])?)?;
    }
    Ok(current)
}
