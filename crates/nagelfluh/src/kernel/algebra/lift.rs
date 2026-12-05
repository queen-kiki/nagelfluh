//! `lift`: one level up in every position (SPEC section 4). Goes through the alternatives of a
//! term and lets each atom lift itself (`Symbol::lift`); and its inverse, atom by atom
//! (`Symbol::lower`). Memoises by term address within one top-level call so shared DAGs
//! (such as closures capturing earlier definitions) lift in linear time. Knows no kind of atom.

use std::{cell::RefCell, collections::HashMap};

use crate::kernel::{
    alternatives::{AlgebraError, Alternative, Former, alternatives, from_alternatives, push_new},
    sum::sum,
    term::Term,
};

thread_local! {
    static LIFT_CACHE: RefCell<Option<HashMap<usize, Term>>> = const { RefCell::new(None) };
}

/// `lift term`: every atom of every alternative one level up.
pub fn lift(term: &Term) -> Result<Term, AlgebraError> {
    let address = term.address();
    let cached = LIFT_CACHE.with(|cell| {
        cell.borrow()
            .as_ref()
            .and_then(|map| map.get(&address).cloned())
    });
    if let Some(lifted) = cached {
        return Ok(lifted);
    }
    let root = LIFT_CACHE.with(|cell| {
        let mut slot = cell.borrow_mut();
        if slot.is_none() {
            *slot = Some(HashMap::new());
            true
        } else {
            false
        }
    });
    let result = lift_uncached(term);
    if let Ok(ref lifted) = result {
        LIFT_CACHE.with(|cell| {
            if let Some(map) = cell.borrow_mut().as_mut() {
                map.insert(address, lifted.clone());
            }
        });
    }
    if root {
        LIFT_CACHE.with(|cell| *cell.borrow_mut() = None);
    }
    result
}

fn lift_uncached(term: &Term) -> Result<Term, AlgebraError> {
    let mut words = Vec::new();
    for (part, word) in alternatives(term).iter().enumerate() {
        let lifted = word.iter().map(Term::lift_atom).collect();
        push_new(&mut words, lifted, Former::Lift { part })?;
    }
    Ok(from_alternatives(words))
}

/// `lift term` for a normal form, which is never over the size bound: lift makes one
/// alternative of each, so it cannot have more than `term`.
pub(in crate::kernel) fn lift_normal_form(term: &Term) -> Term {
    lift(term).expect("lift keeps the number of alternatives of a normal form")
}

/// A normal form one level down, atom by atom; `None` when an atom has nothing one level down.
pub(in crate::kernel) fn lower_normal_form(term: &Term) -> Option<Term> {
    let words = alternatives(term)
        .iter()
        .map(|word| word.iter().map(Term::lower_atom).collect())
        .collect::<Option<Vec<Alternative>>>()?;
    let terms: Vec<Term> = words
        .into_iter()
        .map(|w| from_alternatives(vec![w]))
        .collect();
    sum(&terms).ok()
}
