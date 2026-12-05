//! Builtins: functions the host provides (`add`, `sin`, `length`), as atoms in function
//! position. A builtin is curried: each application takes one argument until it has `arity` of
//! them. A parameter takes a flat tuple of numbers, its domain on an argument on level L `Num*`
//! on that level (`repeated.rs`), or one value of a base type the language cannot look into
//! (`Primitive::parameter_type`), its domain that type on that level; so fit, `dom` and the
//! reports work as for closures. A parameter may also be a function of numbers
//! (`Primitive::parameter_function`): the argument is taken whole and, once the builtin holds
//! every argument, opened on fresh numbers (`opened.rs`). The result is numbers, or one value of such a type
//! (`Primitive::result_type`), which the kernel never computes. An argument whose
//! atoms are on several levels is `MixedLevels` and gives `!`, widths it does not take are
//! `WrongWidths` and give `!`.
//!
//! A filter is a builtin whose host says so (`Primitive::filter`): the kernel knows only that
//! its numbers must be known before any input.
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

use crate::kernel::{
    alternatives::{Alternative, alternatives, from_alternatives},
    anything::anything,
    computed::Computed,
    evaluation::{EvalError, spend_application},
    findings::{Applied, FindingKind, record},
    fitting::part,
    hole::Hole,
    knob::Knob,
    level::levels,
    lift::lift_normal_form,
    literal::{BaseType, Literal},
    number::{IntType, Number, int_type, is_whole, num_type, number},
    opaque::OpaqueType,
    opened::{open, open_type},
    repeated::repeated,
    sum::{nothing, sum},
    term::{Symbol, Term, instance_of},
    tuple::tuple,
};

/// A function a builtin takes as a parameter: how many numbers it is applied to and how many
/// it gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FunctionShape {
    pub takes: usize,
    pub gives: usize,
}

/// What a filter computes over a whole signal. Implemented by the host.
pub trait Filter: Debug + Send + Sync {
    fn name(&self) -> &str;
    /// The filtered signal of `input`, sampled every `step_seconds`, one value per sample.
    fn run(&self, parameters: &[f32], step_seconds: f32, input: &[f32]) -> Vec<f32>;
}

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
    /// The shape of the function parameter `index` takes, when the parameter is a function of
    /// numbers; `None` otherwise. The default: no parameter is.
    fn parameter_function(&self, _index: usize) -> Option<FunctionShape> {
        None
    }
    /// Whether parameter `index` must be known when the program runs, before any input: number
    /// literals and knobs. One that depends on an input is `ParameterNotKnown`. The default: no.
    fn parameter_known(&self, _index: usize) -> bool {
        false
    }
    /// Whether a result that is one value of a base type is computed once per edit, from
    /// numbers known then and whole-track values; otherwise once per frame. The default: per
    /// edit.
    fn per_edit(&self) -> bool {
        true
    }
    /// The filter this is, when its result is a signal filtered over the whole track: its
    /// parameters are numbers known before any input, then the signal, a function of time,
    /// then the time it is read at. The default: none.
    fn filter(&self) -> Option<Arc<dyn Filter>> {
        None
    }
    /// The type atom, on level 1, of the result when it is one value of a base type that is not
    /// numbers; `None` when it is numbers. The default: numbers.
    fn result_type(&self) -> Option<Term> {
        None
    }
    /// Whether `Int` arguments give an `Int` result. The default: no.
    fn preserves_int(&self) -> bool {
        false
    }
    /// Whether the result is always `Int` (even on `Num` arguments). The default: no.
    fn returns_int(&self) -> bool {
        false
    }
}

/// Whether the kernel computes `primitive` on literals: not when the host supplies it, and not
/// when its result is not numbers.
fn computes(primitive: &dyn Primitive) -> bool {
    !primitive.supplied() && primitive.result_type().is_none()
}

/// `type_atom`, a type on level 1, on `level`, at least 1.
pub(in crate::kernel) fn type_on(type_atom: &Term, level: u32) -> Term {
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
pub(in crate::kernel) fn builtin_domain(builtin: &Builtin, held: &[Term]) -> Term {
    let primitive = builtin.primitive.as_ref();
    let level = one_level(&not_functions(primitive, held), &[]).unwrap_or(0);
    domain_on(primitive, held.len(), level)
}

/// What parameter `index` of `primitive` takes for arguments on `level`: `Num*`, its type, or
/// anything where it is a function, which is taken whole.
fn domain_on(primitive: &dyn Primitive, index: usize, level: u32) -> Term {
    if primitive.parameter_function(index).is_some() {
        return anything();
    }
    match primitive.parameter_type(index) {
        Some(type_atom) => type_on(&type_atom, level + 1),
        None => repeated(&num_type(level + 1)),
    }
}

/// The arguments among `held` that are not functions: a function has no level of its own.
fn not_functions(primitive: &dyn Primitive, held: &[Term]) -> Vec<Term> {
    let held = held.iter().enumerate();
    held.filter(|(index, _)| primitive.parameter_function(*index).is_none())
        .map(|(_, argument)| argument.clone())
        .collect()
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
pub(in crate::kernel) fn apply_builtin(
    builtin: &Builtin,
    held: &[Term],
    argument: &Term,
) -> Result<Applied, EvalError> {
    spend_application()?;
    let primitive = builtin.primitive.as_ref();
    let numbers_held = not_functions(primitive, held);
    if primitive.parameter_function(held.len()).is_some() {
        let level = one_level(&numbers_held, &[]).unwrap_or(0);
        let value = take(builtin, held, argument.clone(), level)?;
        return Ok(Applied::taking(value, argument.clone(), true));
    }
    let (mut values, mut taken, mut exact) = (Vec::new(), Vec::new(), true);
    for word in alternatives(argument) {
        let word_term = from_alternatives(vec![word.clone()]);
        let Some(level) = one_level(&numbers_held, &word) else {
            record(FindingKind::MixedLevels);
            taken.push(word_term);
            continue;
        };
        let domain = domain_on(primitive, held.len(), level);
        let fitting = part(&word_term, &domain)?;
        exact &= fitting.exact;
        for fitted in alternatives(&fitting.term) {
            let fitted = from_alternatives(vec![fitted]);
            values.push(take(builtin, held, fitted, level)?);
        }
        taken.push(fitting.term);
    }
    Ok(Applied::taking(sum(&values)?, sum(&taken)?, exact))
}

/// The builtin holding one argument more: again a builtin, or its result when that was the last.
fn take(builtin: &Builtin, held: &[Term], argument: Term, level: u32) -> Result<Term, EvalError> {
    let mut arguments = held.to_vec();
    arguments.push(argument);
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
    let Some(arguments) = with_functions_opened(primitive.as_ref(), arguments, level)? else {
        return Ok(nothing());
    };
    let runs: Vec<Alternative> = arguments.iter().map(run_of).collect();
    let widths: Vec<usize> = runs.iter().map(Vec::len).collect();
    let Some(width) = primitive.result_width(&widths) else {
        record(FindingKind::WrongWidths {
            name: primitive.name().to_owned(),
            widths,
        });
        return Ok(nothing());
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

/// `arguments` with each function among them opened on fresh numbers on `level`, or, when the
/// other arguments are types, replaced by the type of what it gives; `None` when one gives `!`.
fn with_functions_opened(
    primitive: &dyn Primitive,
    arguments: &[Term],
    level: u32,
) -> Result<Option<Vec<Term>>, EvalError> {
    let others = not_functions(primitive, arguments);
    let on_types = others
        .iter()
        .flat_map(alternatives)
        .flatten()
        .any(|a| type_like(&a));
    let mut opened = Vec::with_capacity(arguments.len());
    for (index, argument) in arguments.iter().enumerate() {
        if !on_types && primitive.parameter_known(index) && !known_before_inputs(argument) {
            record(FindingKind::ParameterNotKnown);
            return Ok(None);
        }
        let value = match primitive.parameter_function(index) {
            Some(shape) if on_types => open_type(argument, shape, level)?,
            Some(shape) => open(argument, shape, level)?,
            None => argument.clone(),
        };
        if value == nothing() {
            return Ok(None);
        }
        opened.push(value);
    }
    Ok(Some(opened))
}

/// Whether every atom of `argument` is known when the program runs, before any input: a
/// literal or a knob.
fn known_before_inputs(argument: &Term) -> bool {
    let known = |a: &Term| a.get::<Literal<Number>>().is_some() || a.get::<Knob>().is_some();
    alternatives(argument).iter().flatten().all(known)
}

/// The atoms of an argument, which is one alternative.
pub(in crate::kernel) fn run_of(argument: &Term) -> Alternative {
    alternatives(argument).remove(0)
}

/// Component `i` of `run`; a single number stands for every component.
fn repeat(run: &[Term], i: usize) -> Term {
    run[if run.len() == 1 { 0 } else { i }].clone()
}

/// Whether an atom is a type of values a builtin takes: `Num`, `Int`, a base type, a hole lifted
/// for checking.
fn type_like(atom: &Term) -> bool {
    atom.get::<BaseType<Number>>().is_some()
        || atom.get::<IntType>().is_some()
        || atom.get::<OpaqueType>().is_some()
        || atom.get::<Hole>().is_some_and(|(h, ())| h.up > 0)
}

/// Whether an atom is `Int`-typed: `Int`, a whole number literal, or an unknown/computed value
/// whose lift is `Int`.
pub(in crate::kernel) fn atom_is_int(atom: &Term) -> bool {
    atom.get::<IntType>().is_some()
        || atom
            .get::<Literal<Number>>()
            .is_some_and(|(l, ())| is_whole(l.value.0))
        || atom.lift_atom().get::<IntType>().is_some()
}

/// What the atoms of the arguments are, together.
enum Known {
    Numbers(Vec<Vec<f64>>),
    BaseType,
    NotYet,
}

fn known(runs: &[Alternative]) -> Known {
    if runs.iter().flatten().any(type_like) {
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
pub(in crate::kernel) fn combine(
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
            None if primitive.returns_int()
                || (primitive.preserves_int() && runs.iter().flatten().all(atom_is_int)) =>
            {
                vec![int_type(level); width]
            }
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
