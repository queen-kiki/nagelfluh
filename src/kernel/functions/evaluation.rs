//! Evaluation of programs to normal forms (SPEC section 13, `Term.eval`): the parts first, then
//! the normalising former; a lambda becomes a closure, its body closed over what it reads of
//! the environment (`Program::closed`), an application goes to `apply.rs`. Under
//! `findings::recording` it reports misfits at the program's places (`findings.rs`). Every
//! application spends one step of a budget shared by everything evaluated while it runs,
//! including the evaluations `within` makes on functions. Knows programs and the formers; no
//! kind of atom.

use std::{cell::Cell, sync::Arc};

use crate::kernel::{
    alternatives::AlgebraError,
    apply::apply_detailed,
    boxed::boxed,
    builtin::PrimitiveError,
    closure::closure,
    eval::deep,
    findings::{
        Looked, Parameter, active, at_place, body_wanted, report_application, report_lookup, see,
        seeing_only,
    },
    label::{field, get_reported},
    level::levels,
    lift::{lift, lower_normal_form},
    program::{Program, Written},
    project::project_reported,
    sum::{nothing, sum},
    term::Term,
    tuple::tuple,
};

/// The most applications one evaluation may make, nested evaluations included. Bounds the time
/// of a program whose result is too large to compute.
pub const MAX_APPLICATIONS: usize = 10_000;

/// The most applications the steps of `fold` may make, nested folds together. Their own budget:
/// the folded term bounds the steps (a `nat` chain at most `MAX_UNROLL`), and a fold of folds is
/// work the program asks for, not a runaway evaluation.
pub const MAX_UNROLLED_APPLICATIONS: usize = 1 << 20;

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum EvalError {
    #[error(transparent)]
    Algebra(#[from] AlgebraError),
    #[error(transparent)]
    Primitive(#[from] PrimitiveError),
    #[error("did not finish within {limit} applications")]
    DidNotFinish { limit: usize },
    #[error("variable #{index} is bound neither by a lambda nor by the environment")]
    Unbound { index: usize },
    /// A tuple of functions met an argument alternative holding a universe, which has no fixed
    /// positions to cut at; `alternative` counts the argument's alternatives from 0.
    #[error("cannot cut alternative {alternative} of the argument: it holds a universe")]
    CannotCut { alternative: usize },
    #[error("applying side by side needs more than {limit} heads, tails or pairs")]
    TooManyPieces { limit: usize },
}

/// The applications left, and whether the budget ran out at any point, even where the error
/// was turned into "not shown".
#[derive(Clone, Copy)]
struct Budget {
    left: usize,
    unrolled_left: usize,
    /// Nesting of folds being stepped.
    unrolling: u32,
    ran_out: bool,
}

thread_local! {
    static BUDGET: Cell<Option<Budget>> = const { Cell::new(None) };
}

/// The value of `program`, its free variables taken from `environment`, innermost last.
pub fn evaluate(program: &Program, environment: &[Term]) -> Result<Term, EvalError> {
    with_budget(|| value(program, environment))
}

/// Runs `work` under the budget already running, or under a fresh one. A budget that ran out
/// anywhere inside makes the outermost result an error.
pub(in crate::kernel) fn with_budget<T>(
    work: impl FnOnce() -> Result<T, EvalError>,
) -> Result<T, EvalError> {
    let outermost = BUDGET.get().is_none();
    if outermost {
        BUDGET.set(Some(Budget {
            left: MAX_APPLICATIONS,
            unrolled_left: MAX_UNROLLED_APPLICATIONS,
            unrolling: 0,
            ran_out: false,
        }));
    }
    let result = work();
    if outermost
        && let Some(budget) = BUDGET.take()
        && budget.ran_out
    {
        let limit = match budget.left {
            0 => MAX_APPLICATIONS,
            _ => MAX_UNROLLED_APPLICATIONS,
        };
        return Err(EvalError::DidNotFinish { limit });
    }
    result
}

/// Spends one application; called inside `with_budget` only.
pub(in crate::kernel) fn spend_application() -> Result<(), EvalError> {
    let Some(mut budget) = BUDGET.get() else {
        return Ok(());
    };
    let (left, limit) = match budget.unrolling {
        0 => (&mut budget.left, MAX_APPLICATIONS),
        _ => (&mut budget.unrolled_left, MAX_UNROLLED_APPLICATIONS),
    };
    let spent = left.checked_sub(1);
    *left = spent.unwrap_or(0);
    budget.ran_out |= spent.is_none();
    BUDGET.set(Some(budget));
    match spent {
        Some(_) => Ok(()),
        None => Err(EvalError::DidNotFinish { limit }),
    }
}

/// Runs `work`, the steps of a `fold`, spending from the budget of unrolling.
pub(in crate::kernel) fn unrolling<T>(work: impl FnOnce() -> T) -> T {
    let change = |by: i64| {
        if let Some(mut budget) = BUDGET.get() {
            budget.unrolling = (i64::from(budget.unrolling) + by) as u32;
            BUDGET.set(Some(budget));
        }
    };
    change(1);
    let result = work();
    change(-1);
    result
}

fn value(program: &Program, environment: &[Term]) -> Result<Term, EvalError> {
    let all = |parts: &[Program]| -> Result<Vec<Term>, EvalError> {
        parts.iter().map(|p| value(p, environment)).collect()
    };
    let one = |p: &Program| value(p, environment);
    deep(|| match program {
        Program::Variable(index) => environment
            .len()
            .checked_sub(index + 1)
            .and_then(|at| environment.get(at))
            .cloned()
            .ok_or(EvalError::Unbound { index: *index }),
        Program::Constant(term) | Program::Captured { value: term, .. } => Ok(term.clone()),
        Program::Tuple(parts) => Ok(tuple(&all(parts)?)?),
        Program::Sum(parts) => Ok(sum(&all(parts)?)?),
        Program::Boxed(inside) => Ok(boxed(&one(inside)?)?),
        Program::Lift(inside) => Ok(lift(&one(inside)?)?),
        Program::Project(inside, position) => {
            let looked = project_reported(&one(inside)?, *position, active())?;
            Ok(reported_lookup(looked, false))
        }
        Program::Get(inside, name) => {
            let looked = get_reported(&one(inside)?, name, None, active())?;
            Ok(reported_lookup(looked, true))
        }
        Program::GetAt(inside, name, level) => {
            let looked = get_reported(&one(inside)?, name, Some(*level), active())?;
            Ok(reported_lookup(looked, true))
        }
        Program::Field {
            name,
            content,
            unlevelled,
        } => labelled(name, &one(content)?, *unlevelled),
        Program::Apply(function, argument) => application(&one(function)?, &one(argument)?),
        Program::Define {
            value: bound, body, ..
        } => {
            let mut inner = environment.to_vec();
            inner.push(one(bound)?);
            value(body, &inner)
        }
        Program::At(Written(place), inside) => at_place(Some(*place), || {
            let value = one(inside)?;
            see(*place, &value);
            Ok(value)
        }),
        Program::Lambda {
            domain,
            body,
            scope,
        } => {
            let written_at = match &**domain {
                Program::At(Written(place), _) => Some(*place),
                _ => None,
            };
            let domain = one(domain)?;
            if let Some(parameter) = body_wanted(body) {
                see_body(body, parameter, &domain, environment);
            }
            let closed = match body.closed(environment, &scope.0) {
                Some(closed) => Arc::new(closed),
                None => body.clone(),
            };
            Ok(closure(domain, closed, scope.clone(), written_at))
        }
    })
}

/// Runs `body` once on `parameter`, `!` or the type one level below `domain`, under a budget
/// of its own, seeing the values of its places and reporting nothing. A domain with nothing one
/// level down runs nothing.
fn see_body(body: &Program, parameter: Parameter, domain: &Term, environment: &[Term]) {
    let parameter = match parameter {
        Parameter::Nothing => nothing(),
        Parameter::TypeOfDomain => match lower_normal_form(domain) {
            Some(parameter) => parameter,
            None => return,
        },
    };
    let mut inner = environment.to_vec();
    inner.push(parameter);
    let outer = BUDGET.take();
    let _ = seeing_only(|| with_budget(|| value(body, &inner)));
    BUDGET.set(outer);
}

/// `function argument`, reported when recording.
fn application(function: &Term, argument: &Term) -> Result<Term, EvalError> {
    let recording = active();
    let applied = apply_detailed(function, argument, recording)?;
    if recording {
        report_application(function, argument, &applied);
    }
    Ok(applied.value)
}

/// `name: content` on the level `content` is on, the lowest when it is on several.
fn labelled(name: &str, content: &Term, unlevelled: u32) -> Result<Term, EvalError> {
    let found = levels(content);
    let level = found.first().copied().unwrap_or(unlevelled);
    Ok(field(name, level, content)?)
}

fn reported_lookup(looked: Looked, label: bool) -> Term {
    if active() {
        report_lookup(&looked, label);
    }
    looked.value
}
