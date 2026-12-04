//! Filters: `smooth seconds signal time` reads a filtered version of a signal, a function of
//! time, at `time`. Filtering needs the whole signal, which only the host has, so the kernel
//! describes it: a `FilterFunction` atom in function position, curried over the filter's
//! parameters, the signal and the time, like `iterate`, gives a `Filtered` number not known yet
//! that holds the filter, its parameters, the signal and the time.
//!
//! To hold the signal as data the kernel applies it once to a fresh unknown time and keeps the
//! value, as `iterate` keeps a loop's body. The parameters must be known when the program runs:
//! number literals or knobs; one that depends on an input is `ParameterNotKnown`. On types
//! (checking) the result is `Num`, after the signal is applied to `Num` and gives a number.
//! What a filter computes is the host's `Filter`; this file knows none of them.

use std::{
    any::Any,
    collections::BTreeSet,
    fmt::{self, Debug, Formatter},
    sync::Arc,
};

use super::{
    alternatives::{alternatives, within},
    evaluation::{EvalError, spend_application},
    findings::{Applied, FindingKind, record},
    fitting::AtomPart,
    iterate::step,
    knob::Knob,
    level::levels,
    lift::lift_normal_form,
    literal::{BaseType, Literal},
    looped::{fresh_number, is_number, level_of},
    number::{Number, num_type},
    sum::{nothing, sum},
    term::{Symbol, Term, instance_of},
    tuple::tuple,
    unknown::part_of_one_value,
};

/// What a filter computes over a whole signal. Implemented by the host; `Any`, so a host reads
/// back what it put in.
pub trait Filter: Any + Debug + Send + Sync {
    /// Its name in the environment and in messages; two filters
    /// are the same when they are one instance (`Arc`), whatever their names.
    fn name(&self) -> &str;
    /// How many numbers it takes before the signal.
    fn parameters(&self) -> usize;
    /// The filtered signal of `input`, sampled every `step_seconds`, one value per sample.
    fn run(&self, parameters: &[f32], step_seconds: f32, input: &[f32]) -> Vec<f32>;
}

/// The symbol of a filter in function position; its children are the arguments it holds.
#[derive(Clone, Debug)]
pub struct FilterFunction {
    pub filter: Arc<dyn Filter>,
}

impl PartialEq for FilterFunction {
    fn eq(&self, other: &Self) -> bool {
        instance_of(&self.filter) == instance_of(&other.filter)
    }
}

impl Symbol for FilterFunction {
    type Children = Vec<Term>;

    /// `name (a) (b)`.
    fn display(&self, held: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(self.filter.name())?;
        held.iter()
            .try_for_each(|argument| write!(f, " ({argument})"))
    }

    /// Without arguments it has no level and lifts to itself; with, they are lifted.
    fn lift(&self, held: &Vec<Term>) -> Option<Term> {
        (!held.is_empty())
            .then(|| Term::new(self.clone(), held.iter().map(lift_normal_form).collect()))
    }

    fn levels(&self, held: &Vec<Term>, into: &mut BTreeSet<u32>) {
        for argument in held {
            into.extend(levels(argument));
        }
    }
}

/// The filter computing `filter`, holding no argument.
pub fn filter_function(filter: Arc<dyn Filter>) -> Term {
    Term::new(FilterFunction { filter }, Vec::new())
}

/// The symbol of a filtered signal read at a time, a number on `level`. Children: the
/// parameters (a tuple of literals and knobs), the signal's value at the fresh time, the fresh
/// time (an unknown), and the time it is read at.
#[derive(Clone, Debug)]
pub struct Filtered {
    pub filter: Arc<dyn Filter>,
    pub level: u32,
}

impl PartialEq for Filtered {
    fn eq(&self, other: &Self) -> bool {
        instance_of(&self.filter) == instance_of(&other.filter) && self.level == other.level
    }
}

impl Symbol for Filtered {
    type Children = [Term; 4];

    const INTERNED: bool = true;

    /// The filter itself, not its name: two modules may each have a filter of one name.
    fn instance(&self) -> usize {
        instance_of(&self.filter)
    }

    /// `smooth(parameters; signal)(time)`.
    fn display(&self, children: &[Term; 4], f: &mut Formatter<'_>) -> fmt::Result {
        let [parameters, signal, _, time] = children;
        write!(f, "{}({parameters}; {signal})({time})", self.filter.name())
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

/// The filter holding `held` applied to `argument`, taken whole: again a filter until it holds
/// its parameters, the signal and the time.
pub(super) fn apply_filter(
    function: &FilterFunction,
    held: &[Term],
    argument: &Term,
) -> Result<Applied, EvalError> {
    spend_application()?;
    let mut arguments = held.to_vec();
    arguments.push(argument.clone());
    let count = function.filter.parameters();
    let value = match arguments.split_at_checked(count) {
        Some((parameters, [signal, time])) => {
            let values = alternatives(time)
                .iter()
                .map(|word| on_time(&function.filter, parameters, signal, word))
                .collect::<Result<Vec<_>, _>>()?;
            sum(&values)?
        }
        _ => Term::new(function.clone(), arguments),
    };
    Ok(Applied::taking(value, argument.clone(), true))
}

/// The filter on one alternative of the time: a type when checking, else a `Filtered`.
fn on_time(
    filter: &Arc<dyn Filter>,
    parameters: &[Term],
    signal: &Term,
    time: &[Term],
) -> Result<Term, EvalError> {
    let Some(parameters) = parameters
        .iter()
        .map(one_number)
        .collect::<Option<Vec<Term>>>()
    else {
        record(FindingKind::NotOneNumber);
        return Ok(nothing());
    };
    let [time] = time else {
        record(FindingKind::NotOneNumber);
        return Ok(nothing());
    };
    if !is_number(time) && !is_base_type(time) {
        record(FindingKind::NotOneNumber);
        return Ok(nothing());
    }
    if is_base_type(time) || parameters.iter().any(is_base_type) {
        return typed(signal, time);
    }
    if parameters.iter().any(|p| !known(p)) {
        record(FindingKind::ParameterNotKnown);
        return Ok(nothing());
    }
    described(filter, &parameters, signal, time)
}

/// The type of a filtered signal: `Num` on the time's level, when the signal takes it and gives
/// a number.
fn typed(signal: &Term, time: &Term) -> Result<Term, EvalError> {
    let type_atom = match time.get::<Literal<Number>>() {
        Some((literal, ())) => num_type(literal.level + 1),
        None => time.clone(),
    };
    let value = step(signal, &type_atom)?;
    if value != nothing() && !within(&value, &type_atom) {
        record(FindingKind::NotOneNumber);
        return Ok(nothing());
    }
    Ok(type_atom)
}

/// The `Filtered` of the signal applied to a fresh time.
fn described(
    filter: &Arc<dyn Filter>,
    parameters: &[Term],
    signal: &Term,
    time: &Term,
) -> Result<Term, EvalError> {
    let level = level_of(time);
    let fresh = fresh_number(level);
    let value = step(signal, &fresh)?;
    if value == nothing() {
        return Ok(nothing());
    }
    let Some(body) = one_number(&value).filter(is_number) else {
        record(FindingKind::NotOneNumber);
        return Ok(nothing());
    };
    let filtered = Filtered {
        filter: filter.clone(),
        level,
    };
    let children = [tuple(parameters)?, body, fresh, time.clone()];
    Ok(Term::new(filtered, children))
}

/// The one atom of a term of one alternative of one atom that is a number or a type of them.
fn one_number(term: &Term) -> Option<Term> {
    let [word] = alternatives(term).try_into().ok()?;
    let [atom] = <[Term; 1]>::try_from(word).ok()?;
    (is_number(&atom) || is_base_type(&atom)).then_some(atom)
}

fn is_base_type(atom: &Term) -> bool {
    atom.get::<BaseType<Number>>().is_some()
}

/// Known when the program runs, before any input: a literal or a knob.
fn known(atom: &Term) -> bool {
    atom.get::<Literal<Number>>().is_some() || atom.get::<Knob>().is_some()
}
