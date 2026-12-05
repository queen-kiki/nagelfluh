//! Pure scalar/vector host primitives (`add`, `sin`, `length`, ...): curried atoms in function
//! position that constant-fold on number literals and return `Num`/`Int` on types.

use std::{
    any::Any,
    collections::BTreeSet,
    fmt::{self, Debug, Formatter},
    sync::Arc,
};

use crate::kernel::{
    alternatives::{Alternative, alternatives, from_alternatives},
    evaluation::{EvalError, spend_application},
    findings::{Applied, FindingKind, record},
    fitting::part,
    level::levels,
    lift::{lift_normal_form, lower_normal_form},
    literal::Literal,
    number::{IntType, Number, int_type, is_whole, num_type, number},
    repeated::repeated,
    sum::{nothing, sum},
    term::Symbol,
    term::Term,
    tuple::tuple,
};

/// A host primitive operating on flat tuples of numbers.
pub trait Primitive: Any + Debug + Send + Sync {
    fn name(&self) -> &str;
    fn arity(&self) -> usize;
    fn componentwise(&self) -> bool;
    fn result_width(&self, widths: &[usize]) -> Option<usize>;
    fn compute(&self, arguments: &[Vec<f64>]) -> Result<Vec<f64>, PrimitiveError>;
    fn preserves_int(&self) -> bool {
        false
    }
    fn returns_int(&self) -> bool {
        false
    }
}

/// A primitive that could not compute on widths it takes.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
#[error("{name}: {message}")]
pub struct PrimitiveError {
    pub name: String,
    pub message: String,
}

/// The symbol of a builtin; its children are the arguments it holds so far.
#[derive(Clone, Debug)]
pub struct Builtin {
    pub primitive: Arc<dyn Primitive>,
}

impl PartialEq for Builtin {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.primitive, &other.primitive)
    }
}

impl Symbol for Builtin {
    type Children = Vec<Term>;

    fn display(&self, held: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(self.primitive.name())?;
        held.iter()
            .try_for_each(|argument| write!(f, " ({argument})"))
    }

    fn lift(&self, held: &Vec<Term>) -> Option<Term> {
        (!held.is_empty())
            .then(|| Term::new(self.clone(), held.iter().map(lift_normal_form).collect()))
    }

    fn lower(&self, held: &Vec<Term>) -> Option<Term> {
        let lowered: Option<Vec<Term>> = held.iter().map(lower_normal_form).collect();
        Some(Term::new(self.clone(), lowered?))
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

/// What a builtin holding `held` takes next, on the level of what it holds.
pub(in crate::kernel) fn builtin_domain(held: &[Term]) -> Term {
    let level = one_level(held, &[]).unwrap_or(0);
    repeated(&num_type(level + 1))
}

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

/// `builtin argument`: fits each alternative against `Num*` on its level and computes when full.
pub(in crate::kernel) fn apply_builtin(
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
        let domain = repeated(&num_type(level + 1));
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

fn take(builtin: &Builtin, held: &[Term], argument: Term, level: u32) -> Result<Term, EvalError> {
    let mut arguments = held.to_vec();
    arguments.push(argument);
    if arguments.len() < builtin.primitive.arity() {
        return Ok(Term::new(builtin.clone(), arguments));
    }
    result(&builtin.primitive, &arguments, level)
}

fn result(
    primitive: &Arc<dyn Primitive>,
    arguments: &[Term],
    level: u32,
) -> Result<Term, EvalError> {
    let runs: Vec<Alternative> = arguments
        .iter()
        .map(|arg| alternatives(arg).remove(0))
        .collect();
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

fn repeat(run: &[Term], i: usize) -> Term {
    run[if run.len() == 1 { 0 } else { i }].clone()
}

fn atom_is_int(atom: &Term) -> bool {
    atom.get::<IntType>().is_some()
        || atom
            .get::<Literal<Number>>()
            .is_some_and(|(l, ())| is_whole(l.value.0))
}

fn combine(
    primitive: &Arc<dyn Primitive>,
    runs: &[Alternative],
    width: usize,
    level: u32,
) -> Result<Vec<Term>, PrimitiveError> {
    let numbers: Option<Vec<Vec<f64>>> = runs
        .iter()
        .map(|run| {
            run.iter()
                .map(|a| a.get::<Literal<Number>>().map(|(l, ())| l.value.0))
                .collect()
        })
        .collect();
    if let Some(numbers) = numbers {
        let computed = primitive.compute(&numbers)?;
        if computed.len() != width {
            return Err(PrimitiveError {
                name: primitive.name().to_owned(),
                message: format!("{} numbers, not {width}", computed.len()),
            });
        }
        return Ok(computed.into_iter().map(|x| number(x, level)).collect());
    }
    if primitive.returns_int()
        || (primitive.preserves_int() && runs.iter().flatten().all(atom_is_int))
    {
        Ok(vec![int_type(level); width])
    } else {
        Ok(vec![num_type(level); width])
    }
}
