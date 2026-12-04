//! A tuple of functions applied side by side (SPEC [9.17] to [9.20], `Apply_tup` in the Lean
//! model). `(f, g) X` is the sum, over every pair of sets `A` of heads and `B` of tails such
//! that every `a ++ b` is in `X`, of `(f A), (g B)`; monotone functions make the largest pairs
//! enough. `(f, g, h)` is `f` beside `(g, h)`.
//!
//! The heads and tails are words: the parts, within the domains, of every cut of every
//! alternative of `X`, closed under meeting each other, so a value both of two heads stand for
//! has a head of its own. A head and a tail are related when the alternatives of `X` cover their
//! concatenation. The largest pairs are the concepts of that relation, found by closing the
//! head sets of single tails under intersection. An argument holding a universe has no fixed
//! positions to cut at: an error. Knows closures and the alternatives view; no other kind of
//! atom.

use super::{
    alternatives::{Alternative, alternatives, covers, from_alternatives},
    apply::apply_closure,
    closure::Closure,
    evaluation::EvalError,
    fitting::part,
    lift::lift_normal_form,
    sum::{nothing, sum},
    term::Term,
    tuple::tuple,
};

/// The most heads, tails or pairs of head and tail sets one application side by side may use.
/// The pairs can grow exponentially with the alternatives of the argument; this bounds the work.
pub const MAX_SIDE_BY_SIDE: usize = 256;

/// One alternative of a function position with two or more atoms, applied to `argument`. An atom
/// that is not a function gives `!`.
pub(super) fn apply_side_by_side(atoms: &[Term], argument: &Term) -> Result<Term, EvalError> {
    let functions: Option<Vec<&Closure>> = atoms
        .iter()
        .map(|atom| atom.get::<Closure>().map(|(closure, ())| closure))
        .collect();
    match functions.as_deref() {
        Some([first, rest @ ..]) => apply_row(first, rest, argument),
        _ => Ok(nothing()),
    }
}

/// `first` beside the functions `rest`; `first` alone when `rest` is empty.
fn apply_row(first: &Closure, rest: &[&Closure], argument: &Term) -> Result<Term, EvalError> {
    match rest {
        [] => apply_closure(first, argument),
        [second, others @ ..] => beside(first, (second, others), argument),
    }
}

/// `first` beside the row `rest`, on `argument`.
fn beside(
    first: &Closure,
    rest: (&Closure, &[&Closure]),
    argument: &Term,
) -> Result<Term, EvalError> {
    let words = alternatives(argument);
    if let Some(alternative) = words.iter().position(|w| w.iter().any(covers_runs)) {
        return Err(EvalError::CannotCut { alternative });
    }
    let rest_domain = row_domain(rest)?;
    let (heads, tails) = cut(&words, &first.domain, &rest_domain)?;
    let heads = closed_under_meet(heads)?;
    let tails = closed_under_meet(tails)?;
    let related: Vec<Vec<bool>> = heads
        .iter()
        .map(|head| {
            tails
                .iter()
                .map(|tail| {
                    let joined = [head.as_slice(), tail].concat();
                    words.iter().any(|w| covers(w, &joined))
                })
                .collect()
        })
        .collect();
    let mut results = Vec::new();
    for (head_set, tail_set) in largest_pairs(&related)? {
        let left = apply_closure(first, &sum_of(&heads, &head_set)?)?;
        if left == nothing() {
            continue;
        }
        let right = apply_row(rest.0, rest.1, &sum_of(&tails, &tail_set)?)?;
        results.push(tuple(&[left, right])?);
    }
    Ok(sum(&results)?)
}

/// An atom standing for runs of any length (a universe).
fn covers_runs(atom: &Term) -> bool {
    atom.covers_run(&[])
}

/// The domain of a row of functions: the tuple of their domains.
fn row_domain((second, others): (&Closure, &[&Closure])) -> Result<Term, EvalError> {
    let domains: Vec<Term> = std::iter::once(second)
        .chain(others.iter().copied())
        .map(|closure| closure.domain.clone())
        .collect();
    Ok(tuple(&domains)?)
}

/// The heads within `head_domain` and tails within `tail_domain` of every cut of every word
/// where both parts are not `!`.
fn cut(
    words: &[Alternative],
    head_domain: &Term,
    tail_domain: &Term,
) -> Result<(Vec<Alternative>, Vec<Alternative>), EvalError> {
    let mut heads = Vec::new();
    let mut tails = Vec::new();
    for word in words {
        for position in 0..=word.len() {
            let (head, tail) = word.split_at(position);
            let head_parts = parts(head, head_domain)?;
            let tail_parts = parts(tail, tail_domain)?;
            if head_parts.is_empty() || tail_parts.is_empty() {
                continue;
            }
            add_all(&mut heads, head_parts)?;
            add_all(&mut tails, tail_parts)?;
        }
    }
    Ok((heads, tails))
}

/// The alternatives of the part of `word` within `domain`.
fn parts(word: &[Term], domain: &Term) -> Result<Vec<Alternative>, EvalError> {
    let fitting = part(&from_alternatives(vec![word.to_vec()]), domain)?;
    if fitting.term == nothing() {
        return Ok(Vec::new());
    }
    Ok(alternatives(&fitting.term))
}

/// Adds the words not already in `into`, up to `MAX_SIDE_BY_SIDE`.
fn add_all(into: &mut Vec<Alternative>, words: Vec<Alternative>) -> Result<bool, EvalError> {
    let mut grew = false;
    for word in words {
        if into.contains(&word) {
            continue;
        }
        if into.len() == MAX_SIDE_BY_SIDE {
            return Err(EvalError::TooManyPieces {
                limit: MAX_SIDE_BY_SIDE,
            });
        }
        into.push(word);
        grew = true;
    }
    Ok(grew)
}

/// `words` with the meet of every two of them added, until nothing new comes: the meet of `a`
/// and `b` is the part of `a` within `lift b`, what both stand for.
fn closed_under_meet(mut words: Vec<Alternative>) -> Result<Vec<Alternative>, EvalError> {
    let mut grew = true;
    while grew {
        grew = false;
        for first in 0..words.len() {
            for second in first + 1..words.len() {
                let other = lift_normal_form(&from_alternatives(vec![words[second].clone()]));
                let meet = parts(&words[first], &other)?;
                grew |= add_all(&mut words, meet)?;
            }
        }
    }
    Ok(words)
}

/// The sum of the words of `words` at the marked positions.
fn sum_of(words: &[Alternative], marked: &[bool]) -> Result<Term, EvalError> {
    let chosen: Vec<Term> = words
        .iter()
        .zip(marked)
        .filter(|(_, marked)| **marked)
        .map(|(word, _)| from_alternatives(vec![word.clone()]))
        .collect();
    Ok(sum(&chosen)?)
}

/// A set of heads and a set of tails, as marks over each list.
type MarkedPair = (Vec<bool>, Vec<bool>);

/// The largest pairs (head set, tail set), both not empty, with every head related to every
/// tail: the concepts of `related`, as marks over heads and over tails.
fn largest_pairs(related: &[Vec<bool>]) -> Result<Vec<MarkedPair>, EvalError> {
    let tail_count = related.first().map_or(0, Vec::len);
    let heads_of = |tail: usize| -> Vec<bool> { related.iter().map(|row| row[tail]).collect() };
    let generators: Vec<Vec<bool>> = (0..tail_count)
        .map(heads_of)
        .filter(|heads| heads.iter().any(|&h| h))
        .collect();
    let mut head_sets: Vec<Vec<bool>> = Vec::new();
    let mut waiting = generators.clone();
    while let Some(heads) = waiting.pop() {
        if head_sets.contains(&heads) {
            continue;
        }
        if head_sets.len() == MAX_SIDE_BY_SIDE {
            return Err(EvalError::TooManyPieces {
                limit: MAX_SIDE_BY_SIDE,
            });
        }
        for generator in &generators {
            let meet: Vec<bool> = heads.iter().zip(generator).map(|(a, b)| *a && *b).collect();
            if meet.iter().any(|&h| h) && !head_sets.contains(&meet) {
                waiting.push(meet);
            }
        }
        head_sets.push(heads);
    }
    Ok(head_sets
        .into_iter()
        .map(|heads| {
            let tails = (0..tail_count)
                .map(|tail| related.iter().zip(&heads).all(|(row, &h)| !h || row[tail]))
                .collect();
            (heads, tails)
        })
        .collect())
}
