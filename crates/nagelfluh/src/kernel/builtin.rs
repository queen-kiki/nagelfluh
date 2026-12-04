//! Builtins: functions the host provides (`add`, `sin`, `length`), as atoms in function
//! position. A builtin is curried: each application takes one argument until it has `arity` of
//! them. A parameter takes a flat tuple of numbers, its domain on an argument on level L `Num*`
//! on that level (`repeated.rs`), or one value of a base type the language cannot look into
//! (`Primitive::parameter_type`), its domain that type on that level; so fit, `dom` and the
//! reports work as for closures. The result is numbers, or one value of such a type
//! (`Primitive::result_type`), which the kernel never computes. An argument whose
//! atoms are on several levels is `MixedLevels` and gives `!`, widths it does not take are
//! `WrongWidths` and give `!`.
//!
//! One definition, three behaviours, per component (or per whole vector when the primitive is not
//! componentwise): number literals compute to a literal on their level (when the result is
//! numbers and the host does not supply it); a base type among them gives the result's base type
//! on that level; otherwise the result is a value not known yet that
//! remembers how it was made (`computed.rs`). What a builtin computes is a `Primitive`, an open
//! set the host fills; this file knows none of them. A hole lifted for checking counts as the
//! base type: what is plugged in there is some number. Over 300 lines: application, its three
//! behaviours and the parameter and result types are one definition.

use std::{
    any::Any,
    collections::BTreeSet,
    fmt::{self, Debug, Formatter},
    sync::Arc,
};

use super::{
    alternatives::{Alternative, alternatives, from_alternatives},
    computed::Computed,
    evaluation::{EvalError, spend_application},
    findings::{Applied, FindingKind, record},
    fitting::part,
    hole::Hole,
    level::levels,
    lift::lift_normal_form,
    literal::{BaseType, Literal},
    number::{Number, num_type, number},
    opaque::OpaqueType,
    repeated::repeated,
    sum::sum,
    term::{Symbol, Term, instance_of},
    tuple::tuple,
};

/// What a builtin computes on numbers. Implemented by the host (a module's constant); `Any`, so
/// a host reads back what it put in (its WGSL, say).
pub trait Primitive: Any + Debug + Send + Sync {
    /// Its name in the environment and in messages; two
    /// primitives are the same when they are one instance (`Arc`), whatever their names.
    fn name(&self) -> &str;
    /// How many arguments it takes, one at a time.
    fn arity(&self) -> usize;
    /// Whether it acts component by component, a single number repeated to the width of the
    /// others.
    fn componentwise(&self) -> bool;
    /// The width of its result on arguments of these widths; `None` when it takes no such.
    fn result_width(&self, widths: &[usize]) -> Option<usize>;
    /// Its result on numbers of widths it takes.
    fn compute(&self, arguments: &[Vec<f64>]) -> Result<Vec<f64>, PrimitiveError>;
    /// Whether the host supplies its value when the program runs (a feature of a track read at
    /// a time): it then never computes, not even on number literals, and gives a computed
    /// unknown. The default: it computes.
    fn supplied(&self) -> bool {
        false
    }
    /// The type atom, on level 1, of parameter `index` when it takes one value of a base type
    /// that is not numbers; `None` when it takes numbers. The default: numbers.
    fn parameter_type(&self, _index: usize) -> Option<Term> {
        None
    }
    /// The type atom, on level 1, of the result when it is one value of a base type that is not
    /// numbers; `None` when it is numbers. The default: numbers.
    fn result_type(&self) -> Option<Term> {
        None
    }
}

/// Whether the kernel computes `primitive` on literals: not when the host supplies it, and not
/// when its result is not numbers.
fn computes(primitive: &dyn Primitive) -> bool {
    !primitive.supplied() && primitive.result_type().is_none()
}

/// `type_atom`, a type on level 1, on `level`, at least 1.
pub(super) fn type_on(type_atom: &Term, level: u32) -> Term {
    (1..level).fold(type_atom.clone(), |t, _| lift_normal_form(&t))
}

/// A primitive that could not compute on widths it takes.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
#[error("{name}: {message}")]
pub struct PrimitiveError {
    pub name: String,
    pub message: String,
}

/// The symbol of a builtin; its children are the arguments it holds so far, each a flat tuple.
#[derive(Clone, Debug)]
pub struct Builtin {
    pub primitive: Arc<dyn Primitive>,
}

impl PartialEq for Builtin {
    fn eq(&self, other: &Self) -> bool {
        instance_of(&self.primitive) == instance_of(&other.primitive)
    }
}

impl Symbol for Builtin {
    type Children = Vec<Term>;

    /// `name (a) (b)`.
    fn display(&self, held: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(self.primitive.name())?;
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

/// The builtin computing `primitive`, holding no argument.
pub fn builtin(primitive: Arc<dyn Primitive>) -> Term {
    Term::new(Builtin { primitive }, Vec::new())
}

/// What a builtin holding `held` takes next, on the level of what it holds, level 0 when it
/// holds nothing.
pub(super) fn builtin_domain(builtin: &Builtin, held: &[Term]) -> Term {
    let level = one_level(held, &[]).unwrap_or(0);
    domain_on(builtin.primitive.as_ref(), held.len(), level)
}

/// What parameter `index` of `primitive` takes for arguments on `level`: `Num*`, or its type.
fn domain_on(primitive: &dyn Primitive, index: usize, level: u32) -> Term {
    match primitive.parameter_type(index) {
        Some(type_atom) => type_on(&type_atom, level + 1),
        None => repeated(&num_type(level + 1)),
    }
}

/// The one level of the atoms of `held` and `word`; 0 when they have none, `None` when several.
fn one_level(held: &[Term], word: &[Term]) -> Option<u32> {
    let mut found = BTreeSet::new();
    for argument in held {
        found.extend(levels(argument));
    }
    word.iter().for_each(|atom| atom.levels(&mut found));
    match found.len() {
        0 => Some(0),
        1 => found.first().copied(),
        _ => None,
    }
}

/// `builtin argument`: each alternative of `argument` on its own, the part that fits the domain
/// on its level taken as the next argument.
pub(super) fn apply_builtin(
    builtin: &Builtin,
    held: &[Term],
    argument: &Term,
) -> Result<Applied, EvalError> {
    spend_application()?;
    let (mut values, mut taken, mut exact) = (Vec::new(), Vec::new(), true);
    for word in alternatives(argument) {
        let word_term = from_alternatives(vec![word.clone()]);
        let Some(level) = one_level(held, &word) else {
            record(FindingKind::MixedLevels);
            taken.push(word_term);
            continue;
        };
        let domain = domain_on(builtin.primitive.as_ref(), held.len(), level);
        let fitting = part(&word_term, &domain)?;
        exact &= fitting.exact;
        for fitted in alternatives(&fitting.term) {
            values.push(take(builtin, held, fitted, level)?);
        }
        taken.push(fitting.term);
    }
    Ok(Applied::taking(sum(&values)?, sum(&taken)?, exact))
}

/// The builtin holding one argument more: again a builtin, or its result when that was the last.
fn take(
    builtin: &Builtin,
    held: &[Term],
    argument: Alternative,
    level: u32,
) -> Result<Term, EvalError> {
    let mut arguments = held.to_vec();
    arguments.push(from_alternatives(vec![argument]));
    if arguments.len() < builtin.primitive.arity() {
        return Ok(Term::new(builtin.clone(), arguments));
    }
    result(&builtin.primitive, &arguments, level)
}

/// The result of `primitive` on all its arguments, on `level`.
fn result(
    primitive: &Arc<dyn Primitive>,
    arguments: &[Term],
    level: u32,
) -> Result<Term, EvalError> {
    let runs: Vec<Alternative> = arguments.iter().map(run_of).collect();
    let widths: Vec<usize> = runs.iter().map(Vec::len).collect();
    let Some(width) = primitive.result_width(&widths) else {
        record(FindingKind::WrongWidths {
            name: primitive.name().to_owned(),
            widths,
        });
        return Ok(super::sum::nothing());
    };
    let atoms = match primitive.componentwise() {
        true => (0..width)
            .map(|i| {
                let component: Vec<Alternative> = runs.iter().map(|r| vec![repeat(r, i)]).collect();
                Ok(combine(primitive, &component, 1, level)?.remove(0))
            })
            .collect::<Result<Vec<_>, PrimitiveError>>()?,
        false => combine(primitive, &runs, width, level)?,
    };
    Ok(tuple(&atoms)?)
}

/// The atoms of an argument, which is one alternative.
pub(super) fn run_of(argument: &Term) -> Alternative {
    alternatives(argument).remove(0)
}

/// Component `i` of `run`; a single number stands for every component.
fn repeat(run: &[Term], i: usize) -> Term {
    run[if run.len() == 1 { 0 } else { i }].clone()
}

/// What the atoms of the arguments are, together.
enum Known {
    Numbers(Vec<Vec<f64>>),
    BaseType,
    NotYet,
}

fn known(runs: &[Alternative]) -> Known {
    let atoms = || runs.iter().flatten();
    let type_like = |a: &Term| {
        a.get::<BaseType<Number>>().is_some()
            || a.get::<OpaqueType>().is_some()
            || a.get::<Hole>().is_some_and(|(h, ())| h.up > 0)
    };
    if atoms().any(type_like) {
        return Known::BaseType;
    }
    let numbers: Option<Vec<Vec<f64>>> = runs
        .iter()
        .map(|run| {
            run.iter()
                .map(|a| a.get::<Literal<Number>>().map(|(l, ())| l.value.0))
                .collect()
        })
        .collect();
    numbers.map_or(Known::NotYet, Known::Numbers)
}

/// The three behaviours on arguments `runs` whose result has `width` atoms, on `level`.
pub(super) fn combine(
    primitive: &Arc<dyn Primitive>,
    runs: &[Alternative],
    width: usize,
    level: u32,
) -> Result<Vec<Term>, PrimitiveError> {
    match known(runs) {
        Known::Numbers(numbers) if computes(primitive.as_ref()) => {
            let computed = primitive.compute(&numbers)?;
            if computed.len() != width {
                return Err(PrimitiveError {
                    name: primitive.name().to_owned(),
                    message: format!("{} numbers, not {width}", computed.len()),
                });
            }
            Ok(computed.into_iter().map(|x| number(x, level)).collect())
        }
        Known::BaseType => Ok(match primitive.result_type() {
            Some(type_atom) => vec![type_on(&type_atom, level); width],
            None => vec![num_type(level); width],
        }),
        Known::Numbers(_) | Known::NotYet => {
            let arguments: Vec<Term> = runs
                .iter()
                .map(|r| from_alternatives(vec![r.clone()]))
                .collect();
            let component = |k: usize| (width != 1).then_some(k);
            Ok((0..width)
                .map(|k| Computed::term(primitive.clone(), arguments.clone(), component(k), level))
                .collect())
        }
    }
}
