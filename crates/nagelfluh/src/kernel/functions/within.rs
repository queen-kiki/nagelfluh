//! `within a b` as a function of the language: `#true` or `#false` for each alternative of `a`,
//! as it is or is not within `b`. The one way a program sees that something does not fit; a
//! domain only keeps what does. On a type it answers about the type, not each value of it.

use std::{
    collections::BTreeSet,
    fmt::{self, Formatter},
};

use crate::kernel::{
    alternatives::{alternatives, from_alternatives, within},
    evaluation::{EvalError, spend_application},
    findings::Applied,
    level::levels,
    lift::{lift_normal_form, lower_normal_form},
    named::named,
    sum::sum,
    term::{Symbol, Term},
};

const TRUE: &str = "true";
const FALSE: &str = "false";

/// The symbol of `within`; its children are the arguments it holds so far (0 or 1).
#[derive(PartialEq, Clone, Debug)]
pub struct Within;

impl Symbol for Within {
    type Children = Vec<Term>;

    fn display(&self, held: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("within")?;
        held.iter()
            .try_for_each(|argument| write!(f, " ({argument})"))
    }

    fn lift(&self, held: &Vec<Term>) -> Option<Term> {
        (!held.is_empty()).then(|| Term::new(Within, held.iter().map(lift_normal_form).collect()))
    }

    fn lower(&self, held: &Vec<Term>) -> Option<Term> {
        let lowered: Option<Vec<Term>> = held.iter().map(lower_normal_form).collect();
        Some(Term::new(Within, lowered?))
    }

    fn levels(&self, held: &Vec<Term>, into: &mut BTreeSet<u32>) {
        for argument in held {
            into.extend(levels(argument));
        }
    }
}

/// `within`, holding no argument.
pub fn within_fn() -> Term {
    Term::new(Within, Vec::new())
}

/// `within` holding `held` applied to `argument`: the whole argument is taken.
pub(in crate::kernel) fn apply_within(
    held: &[Term],
    argument: &Term,
) -> Result<Applied, EvalError> {
    spend_application()?;
    let value = match held {
        [] => Term::new(Within, vec![argument.clone()]),
        [a, ..] => answers(a, argument)?,
    };
    Ok(Applied::taking(value, argument.clone(), true))
}

/// `#true` or `#false` for each alternative of `a`.
fn answers(a: &Term, b: &Term) -> Result<Term, EvalError> {
    let answers: Vec<Term> = alternatives(a)
        .into_iter()
        .map(|word| match within(&from_alternatives(vec![word]), b) {
            true => named(TRUE, 0),
            false => named(FALSE, 0),
        })
        .collect();
    Ok(sum(&answers)?)
}
