//! Strict evaluation by environments. `evaluate` takes a term and an environment of values to a
//! value: the children are evaluated first, then the symbol's rule is tried; a term the rule
//! returns is evaluated in turn. A node whose rule does not fire is a value as it is. Values are
//! remembered by address for the length of a session, so a shared value is evaluated once.
//!
//! Knows terms, symbols and variables; knows no particular former. Evaluation has no budget: it
//! terminates when every rule it meets makes the term smaller.

use std::{cell::RefCell, collections::HashMap};

use crate::kernel::{param::Param, term::Term};

/// Stack kept free before an evaluation nests deeper, and the size of each new segment, bytes.
const STACK_RED_ZONE: usize = 256 * 1024;
const STACK_SEGMENT: usize = 8 * 1024 * 1024;

/// Closed terms and values by address, to their value; the key's term is kept alive.
type Session = HashMap<usize, (Term, Term)>;

thread_local! {
    static SESSION: RefCell<Option<Session>> = const { RefCell::new(None) };
}

/// Runs `work` on a fresh stack segment when little of the current one is left: every walk
/// whose depth follows the depth of a value goes through it, so a deep term cannot overflow.
pub fn deep<T>(work: impl FnOnce() -> T) -> T {
    stacker::maybe_grow(STACK_RED_ZONE, STACK_SEGMENT, work)
}

/// Runs `work` in a session: values found inside it are shared with every later evaluation in
/// it. Nested calls join the session already running.
pub fn session<T>(work: impl FnOnce() -> T) -> T {
    let outermost = SESSION.with(|s| {
        let mut s = s.borrow_mut();
        let outermost = s.is_none();
        if outermost {
            *s = Some(Session::default());
        }
        outermost
    });
    let result = work();
    if outermost {
        SESSION.with(|s| s.borrow_mut().take());
    }
    result
}

/// The value of a closed term.
pub fn evaluate_closed(term: &Term) -> Term {
    session(|| evaluate(term, &[]))
}

/// Evaluates `term` in `env`, the values of its free variables, innermost last.
pub fn evaluate(term: &Term, env: &[Term]) -> Term {
    if env.is_empty()
        && let Some(value) = recall(term)
    {
        return value;
    }
    let value = deep(|| evaluate_node(term, env));
    if env.is_empty() {
        remember(term, &value);
    }
    remember(&value, &value);
    value
}

fn recall(term: &Term) -> Option<Term> {
    SESSION.with(|s| {
        s.borrow()
            .as_ref()?
            .get(&term.address())
            .map(|(_, value)| value.clone())
    })
}

/// Outside a session nothing is remembered.
fn remember(term: &Term, value: &Term) {
    SESSION.with(|s| {
        if let Some(session) = s.borrow_mut().as_mut() {
            session.insert(term.address(), (term.clone(), value.clone()));
        }
    });
}

fn evaluate_node(term: &Term, env: &[Term]) -> Term {
    if let Some((Param(k), ())) = term.get::<Param>() {
        let at = env.len() as i32 - 1 - k;
        return usize::try_from(at)
            .ok()
            .and_then(|i| env.get(i))
            .cloned()
            .unwrap_or(term.clone());
    }
    let node = term
        .clone()
        .map_children(&mut |child| evaluate(&child, env));
    match node.step() {
        Ok(next) => evaluate(&next, &[]),
        Err(value) => value,
    }
}
