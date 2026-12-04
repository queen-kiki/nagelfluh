//! Strict evaluation by environments: normalisation by evaluation. `evaluate` takes a term and an
//! environment of values to a value; `apply` enters a closure; `read_back` turns a value into a
//! term again, under binders too. An argument is evaluated once before it is bound, and a value
//! is never evaluated again: values are remembered by address for the length of a session.
//!
//! A value is a term whose children are values, or a `Closure`. A symbol's `rule` receives its
//! children evaluated; a term it returns is evaluated in turn. A node whose rule does not fire is
//! a value as it is: a constructor (a tuple, a number) or a neutral (stuck on a given).
//!
//! Only checked terms are evaluated, and every checked term terminates, so evaluation has no
//! budget. Over 300 lines: one evaluator and its read-back, which share the session.

use std::{
    cell::RefCell,
    collections::HashMap,
    fmt::{self, Formatter},
};

use super::{
    function::{Apply, Closure, Enter, Lam},
    param::Param,
    term::{Symbol, Term},
};

/// Stack kept free before an evaluation nests deeper, and the size of each new segment, bytes.
const STACK_RED_ZONE: usize = 256 * 1024;
const STACK_SEGMENT: usize = 8 * 1024 * 1024;

/// A variable of read-back, as a de Bruijn level: the number of binders outside its own. A
/// neutral value.
#[derive(PartialEq, Clone, Debug)]
pub struct Level(pub i32);

impl Symbol for Level {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "level {}", self.0)
    }
}

/// What a session remembers.
#[derive(Default)]
struct Session {
    /// Closed terms and values by address, to their value; the key's term is kept alive.
    values: HashMap<usize, (Term, Term)>,
    /// Steps of `iterate` unrolled so far.
    unrolled: usize,
}

/// Runs `work` on a fresh stack segment when little of the current one is left: every walk
/// whose depth follows the depth of a value goes through it, so a deep program cannot overflow.
pub fn deep<T>(work: impl FnOnce() -> T) -> T {
    stacker::maybe_grow(STACK_RED_ZONE, STACK_SEGMENT, work)
}

/// Steps of `iterate` one session unrolls in all, nested or not; past it an `iterate` stays a
/// loop. Bounds the depth of the values (and so of every walk over them) by the program's text
/// rather than by its work: nested loops of 100 by 100 overflowed the stack.
pub const UNROLL_BUDGET: usize = 4096;

/// Takes one unrolled step from the session's budget; false once it is spent. Outside a session
/// nothing is counted.
pub fn unroll_step() -> bool {
    SESSION.with(|s| match s.borrow_mut().as_mut() {
        Some(session) if session.unrolled >= UNROLL_BUDGET => false,
        Some(session) => {
            session.unrolled += 1;
            true
        }
        None => true,
    })
}

thread_local! {
    static SESSION: RefCell<Option<Session>> = const { RefCell::new(None) };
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

fn with<T>(f: impl FnOnce(&mut Session) -> T) -> T {
    SESSION.with(|s| {
        f(s.borrow_mut()
            .as_mut()
            .expect("evaluation runs inside a session"))
    })
}

/// The value of a closed term.
pub fn evaluate_closed(term: &Term) -> Term {
    session(|| evaluate(term, &[]))
}

/// Applies a function value to an argument value.
pub fn apply(function: &Term, argument: &Term) -> Term {
    evaluate_closed(&Term::new(
        Apply::default(),
        (function.clone(), [argument.clone()]),
    ))
}

/// The normal form of a closed term as a term: evaluated, then read back.
pub fn normalize(term: &Term) -> Term {
    session(|| read_back(&evaluate_closed(term)))
}

/// Evaluates `term` in `env`, the values of its free variables, innermost last.
pub fn evaluate(term: &Term, env: &[Term]) -> Term {
    if env.is_empty()
        && let Some(value) = with(|s| s.values.get(&term.address()).map(|(_, v)| v.clone()))
    {
        return value;
    }
    let value = stacker::maybe_grow(STACK_RED_ZONE, STACK_SEGMENT, || evaluate_node(term, env));
    if env.is_empty() {
        remember(term, &value);
    }
    remember(&value, &value);
    value
}

fn remember(term: &Term, value: &Term) {
    with(|s| {
        s.values
            .insert(term.address(), (term.clone(), value.clone()))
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
    if let Some((Lam(hint), body)) = term.get::<Lam>() {
        return Term::new(Closure(hint.clone()), (body.clone(), env.to_vec()));
    }
    if let Some((Enter(_), (body, inner))) = term.get::<Enter>() {
        return evaluate(body, inner);
    }
    if term.get::<Closure>().is_some() || term.get::<Level>().is_some() {
        return term.clone();
    }
    let node = term
        .clone()
        .map_children(&mut |child| evaluate(&child, env));
    match node.step() {
        Ok(next) => evaluate(&next, &[]),
        Err(value) => value,
    }
}

/// A value as a term: a closure becomes a λ around its body evaluated on a fresh variable.
/// Remembers by address and depth, so a shared value is read back once.
pub fn read_back(value: &Term) -> Term {
    read_back_at(value, 0)
}

/// A value as a term under `depth` binders, whose variables are the levels `0 .. depth`.
pub fn read_back_at(value: &Term, depth: i32) -> Term {
    session(|| ReadBack::default().term(value, depth))
}

#[derive(Default)]
struct ReadBack {
    done: HashMap<(usize, i32), Term>,
    alive: Vec<Term>,
}

impl ReadBack {
    fn term(&mut self, value: &Term, depth: i32) -> Term {
        let key = (value.address(), depth);
        if let Some(term) = self.done.get(&key) {
            return term.clone();
        }
        let term = stacker::maybe_grow(STACK_RED_ZONE, STACK_SEGMENT, || self.node(value, depth));
        self.done.insert(key, term.clone());
        self.alive.push(value.clone());
        term
    }

    fn node(&mut self, value: &Term, depth: i32) -> Term {
        if let Some((Closure(hint), (body, env))) = value.get::<Closure>() {
            let mut env = env.clone();
            env.push(Term::new(Level(depth), ()));
            let inner = evaluate(body, &env);
            return Term::new(Lam(hint.clone()), self.term(&inner, depth + 1));
        }
        if let Some((Level(level), ())) = value.get::<Level>() {
            return Term::new(Param(depth - 1 - level), ());
        }
        value
            .clone()
            .map_children(&mut |child| self.term(&child, depth))
    }
}
