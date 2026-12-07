//! Arithmetic and vectors: the core operators and the native math intrinsics, each an operation
//! on data computed in f32 as a shader computes, so a number the core gives is the number a
//! shader would give. The entries are in `arithmetic_table.rs`; this file turns each into an
//! operation of the core and the function over it that a program applies.
//!
//! An operation is given sets of vectors [21.2]. Of few vectors it gives the result of each
//! combination; of more, such as a type, every vector the results can be: their widths, whole
//! where the entry keeps whole numbers. Vectors whose widths the entry does not take together
//! give nothing, and the operation says it does not take them all. Over 300 lines: the shapes
//! of an entry, what an operation knows of its arguments, and the function around it.

use std::sync::{Arc, LazyLock};

use nagelfluh_core::{
    data::{Atom, Atoms, Data, DataError, Kind, Leaf, LeafSet, Token},
    program::{Operation, Operator, Program, Written},
    run::run,
    value::Value,
};

use crate::native::{Member, NativeModule};

use super::arithmetic_table::{MATH_INTRINSICS, OPERATORS};

/// The name of the native math intrinsics module.
pub const MATH_NAME: &str = "math";

/// Vectors have one to four components, as in a shader; one is a scalar.
pub const VECTOR_WIDTHS: std::ops::RangeInclusive<usize> = 1..=4;

/// The most combinations of arguments an operation computes one by one. Past it the arguments
/// are taken as their types.
const MAX_EXACT: usize = 256;

/// The names the parameters of an entry's function are written with.
const PARAMETERS: [&str; 3] = ["a", "b", "c"];

/// How an entry computes and what it takes. Closed: the widths and computation of each shape are
/// spelled out here. Each computes in f32; the core's numbers are f64, so `computed` rounds the
/// arguments to f32 and widens the exact f32 result.
#[derive(Clone, Copy, Debug)]
pub enum Shape {
    /// Component by component; a scalar argument is used for every component.
    Map1(fn(f32) -> f32),
    Map2(fn(f32, f32) -> f32),
    Map3(fn(f32, f32, f32) -> f32),
    /// A vector to a scalar.
    Reduce1(fn(&[f32]) -> f32),
    /// Two vectors of the same size to a scalar.
    Reduce2(fn(&[f32], &[f32]) -> f32),
}

/// One entry of the table: its name, how it computes, and whether it keeps `Int`.
#[derive(Debug)]
pub struct Entry {
    pub name: &'static str,
    pub shape: Shape,
    pub preserves_int: bool,
    pub returns_int: bool,
}

impl Shape {
    fn arity(self) -> usize {
        match self {
            Shape::Map1(_) | Shape::Reduce1(_) => 1,
            Shape::Map2(_) | Shape::Reduce2(_) => 2,
            Shape::Map3(_) => 3,
        }
    }

    /// The number of components of the result, given those of the arguments.
    fn result_width(self, widths: &[usize]) -> Option<usize> {
        match self {
            Shape::Map1(_) | Shape::Map2(_) | Shape::Map3(_) => {
                let width = widths.iter().copied().max()?;
                widths
                    .iter()
                    .all(|&w| w == 1 || w == width)
                    .then_some(width)
            }
            Shape::Reduce1(_) => (widths[0] > 1).then_some(1),
            Shape::Reduce2(_) => (widths[0] > 1 && widths[0] == widths[1]).then_some(1),
        }
    }
}

/// What an operation knows of one argument.
enum Numbers {
    /// The vectors it holds.
    Few(Vec<Vec<f64>>),
    /// More vectors than are computed one by one: the widths they have, and whether every
    /// component is whole.
    Many { widths: Vec<usize>, whole: bool },
}

impl Numbers {
    /// The vectors of numbers on level 0 in `data`; whatever else it holds is not taken.
    fn of(data: &Data) -> Result<Numbers, DataError> {
        if let Some(tuples) = data.tuples(MAX_EXACT)? {
            return Ok(Numbers::Few(
                tuples.iter().filter_map(|tuple| vector(tuple)).collect(),
            ));
        }
        let mut widths = Vec::new();
        for width in VECTOR_WIDTHS {
            if !data.meet(&vectors_of(width, &NUMBER))?.holds_nothing()? {
                widths.push(width);
            }
        }
        let whole = data
            .meet(&vectors(&NUMBER))?
            .within(&vectors(&[Kind::Whole]))?;
        Ok(Numbers::Many { widths, whole })
    }

    fn widths(&self) -> Vec<usize> {
        match self {
            Numbers::Few(vectors) => {
                let mut widths: Vec<usize> = vectors.iter().map(Vec::len).collect();
                widths.sort_unstable();
                widths.dedup();
                widths
            }
            Numbers::Many { widths, .. } => widths.clone(),
        }
    }

    fn whole(&self) -> bool {
        match self {
            Numbers::Few(vectors) => vectors.iter().flatten().all(|x| x.fract() == 0.0),
            Numbers::Many { whole, .. } => *whole,
        }
    }
}

/// The kinds of leaf that are numbers.
const NUMBER: [Kind; 2] = [Kind::Whole, Kind::Fraction];

/// A tuple as a vector: one to four numbers on level 0.
fn vector(tuple: &[Atom]) -> Option<Vec<f64>> {
    let number = |atom: &Atom| match atom {
        Atom::Leaf(Leaf {
            token: Token::Number(bits),
            level: 0,
        }) => Some(f64::from_bits(*bits)),
        _ => None,
    };
    let numbers: Vec<f64> = tuple.iter().map(number).collect::<Option<_>>()?;
    VECTOR_WIDTHS.contains(&numbers.len()).then_some(numbers)
}

/// Every vector of `width` leaves of `kinds` on level 0.
fn vectors_of(width: usize, kinds: &[Kind]) -> Data {
    let component = Data::kinds(kinds, 0);
    (0..width).fold(Data::unit(), |vector, _| {
        vector
            .tuple(&component)
            .expect("a vector is one alternative")
    })
}

/// Every vector of leaves of `kinds` on level 0.
fn vectors(kinds: &[Kind]) -> Data {
    VECTOR_WIDTHS.fold(Data::nothing(), |all, width| {
        all.sum(&vectors_of(width, kinds))
    })
}

/// One vector as data.
fn vector_data(numbers: &[f64]) -> Data {
    let atoms: Vec<Atom> = numbers
        .iter()
        .map(|x| Atom::Leaf(Leaf::new(Token::number(*x), 0)))
        .collect();
    Data::of_tuple(&atoms)
}

/// An entry of the table as an operation of the core.
#[derive(Debug)]
struct Arithmetic(&'static Entry);

impl Operation for Arithmetic {
    fn name(&self) -> &str {
        self.0.name
    }

    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError> {
        let numbers: Vec<Numbers> = arguments
            .iter()
            .map(Numbers::of)
            .collect::<Result<_, _>>()?;
        match each_combination(&numbers) {
            Some(combinations) => Ok(combinations
                .iter()
                .filter_map(|arguments| computed(self.0, arguments))
                .fold(Data::nothing(), |all, result| {
                    all.sum(&vector_data(&result))
                })),
            None => Ok(self.every_result(&numbers)),
        }
    }

    /// Vectors of widths the entry does not take together have no result.
    fn takes_all(&self, arguments: &[Data]) -> Result<bool, DataError> {
        let numbers: Vec<Numbers> = arguments
            .iter()
            .map(Numbers::of)
            .collect::<Result<_, _>>()?;
        let widths: Vec<Vec<usize>> = numbers.iter().map(Numbers::widths).collect();
        let taken = |widths: &Vec<usize>| self.0.shape.result_width(widths).is_some();
        Ok(combinations(&widths).iter().all(taken))
    }
}

impl Arithmetic {
    /// Every vector a result can be for arguments of these widths: whole where the entry gives
    /// whole numbers, or keeps them and every argument is whole.
    fn every_result(&self, numbers: &[Numbers]) -> Data {
        let entry = self.0;
        let whole =
            entry.returns_int || (entry.preserves_int && numbers.iter().all(Numbers::whole));
        let kinds: &[Kind] = if whole { &[Kind::Whole] } else { &NUMBER };
        let widths: Vec<Vec<usize>> = numbers.iter().map(Numbers::widths).collect();
        let mut results: Vec<usize> = combinations(&widths)
            .iter()
            .filter_map(|widths| entry.shape.result_width(widths))
            .collect();
        results.sort_unstable();
        results.dedup();
        results.into_iter().fold(Data::nothing(), |all, width| {
            all.sum(&vectors_of(width, kinds))
        })
    }
}

/// One choice from each list, in every way.
fn combinations<T: Clone>(lists: &[Vec<T>]) -> Vec<Vec<T>> {
    let mut chosen = vec![Vec::new()];
    for list in lists {
        let mut longer = Vec::new();
        for so_far in &chosen {
            for next in list {
                longer.push(so_far.iter().cloned().chain([next.clone()]).collect());
            }
        }
        chosen = longer;
    }
    chosen
}

/// Every combination of the arguments' vectors, when each argument holds few and there are at
/// most `MAX_EXACT` in all.
fn each_combination(numbers: &[Numbers]) -> Option<Vec<Vec<Vec<f64>>>> {
    let few: Vec<Vec<Vec<f64>>> = numbers
        .iter()
        .map(|numbers| match numbers {
            Numbers::Few(vectors) => Some(vectors.clone()),
            Numbers::Many { .. } => None,
        })
        .collect::<Option<_>>()?;
    let count: usize = few.iter().map(Vec::len).product();
    (count <= MAX_EXACT).then(|| combinations(&few))
}

/// An entry on vectors, in f32; a scalar argument repeats for every component. `None` for
/// widths the entry does not take.
fn computed(entry: &Entry, arguments: &[Vec<f64>]) -> Option<Vec<f64>> {
    let numbers: Vec<Vec<f32>> = arguments
        .iter()
        .map(|argument| argument.iter().map(|&x| x as f32).collect())
        .collect();
    let widths: Vec<usize> = numbers.iter().map(Vec::len).collect();
    let width = entry.shape.result_width(&widths)?;
    let at = |a: usize, i: usize| numbers[a][if numbers[a].len() == 1 { 0 } else { i }];
    let result: Vec<f32> = match entry.shape {
        Shape::Map1(f) => (0..width).map(|i| f(at(0, i))).collect(),
        Shape::Map2(f) => (0..width).map(|i| f(at(0, i), at(1, i))).collect(),
        Shape::Map3(f) => (0..width)
            .map(|i| f(at(0, i), at(1, i), at(2, i)))
            .collect(),
        Shape::Reduce1(f) => vec![f(&numbers[0])],
        Shape::Reduce2(f) => vec![f(&numbers[0], &numbers[1])],
    };
    Some(result.into_iter().map(f64::from).collect())
}

/// The numbers after a number, or before it, on the level of that number: a relation between
/// numbers, as data. `above x` is what is larger than `x`, so `(x :: Num) -> above x` is the
/// type of the functions that give more than they are given. Unlike the arithmetic it takes a
/// number on any level, so that it can be written in a type.
#[derive(Debug)]
struct Beyond {
    name: &'static str,
    after: bool,
}

/// `above` and `below`, by name.
const BOUNDS: [Beyond; 2] = [
    Beyond {
        name: "above",
        after: true,
    },
    Beyond {
        name: "below",
        after: false,
    },
];

impl Operation for Beyond {
    fn name(&self) -> &str {
        self.name
    }

    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError> {
        Ok(arguments
            .first()
            .map_or_else(Data::nothing, |of| of.beyond(self.after)))
    }

    /// Only a number has numbers after it.
    fn takes_all(&self, arguments: &[Data]) -> Result<bool, DataError> {
        match arguments.first() {
            Some(of) => of.within(&a_number_on_any_level()),
            None => Ok(false),
        }
    }
}

fn a_number_on_any_level() -> Data {
    Data::atoms(Atoms::leaves(LeafSet::kinds_on_every_level(&NUMBER)))
}

/// The function a program applies for a bound: on one number.
fn bound(bound: &'static Beyond) -> Value {
    let operation = Program::Operate {
        operator: Operator(Arc::new(Beyond {
            name: bound.name,
            after: bound.after,
        })),
        level: 0,
        arguments: vec![Program::Variable(0)],
    };
    let function = Program::Lambda {
        parameter: Written(PARAMETERS[0].into()),
        domain: Arc::new(Program::Constant(a_number_on_any_level())),
        body: Arc::new(operation),
    };
    let made = run(&function, &[]).expect("a function of constants runs");
    made.value
}

/// The function a program applies for an entry: one parameter per argument, each any vector
/// of numbers, around the entry's operation.
fn function(entry: &'static Entry) -> Value {
    let arity = entry.shape.arity();
    let domain = Arc::new(Program::Constant(vectors(&NUMBER)));
    let operation = Program::Operate {
        operator: Operator(Arc::new(Arithmetic(entry))),
        level: 0,
        arguments: (0..arity).rev().map(Program::Variable).collect(),
    };
    let function = (0..arity)
        .rev()
        .fold(operation, |body, parameter| Program::Lambda {
            parameter: Written(PARAMETERS[parameter].into()),
            domain: domain.clone(),
            body: Arc::new(body),
        });
    let made = run(&function, &[]).expect("a function of constants runs");
    made.value
}

/// The functions of a table, each made once: two uses of `add` are one function.
fn functions(entries: &'static [Entry]) -> Vec<(String, Value)> {
    entries
        .iter()
        .map(|entry| (entry.name.to_owned(), function(entry)))
        .collect()
}

static OPERATOR_FUNCTIONS: LazyLock<Vec<(String, Value)>> = LazyLock::new(|| functions(OPERATORS));
static MATH_FUNCTIONS: LazyLock<Vec<(String, Value)>> = LazyLock::new(|| {
    let bounds = BOUNDS.iter().map(|of| (of.name.to_owned(), bound(of)));
    functions(MATH_INTRINSICS)
        .into_iter()
        .chain(bounds)
        .collect()
});

/// The core operators on `Num`, `add`, `sub`, `mul`, `div` and `neg`, each by its name.
pub fn operators() -> Vec<(String, Value)> {
    OPERATOR_FUNCTIONS.clone()
}

/// The native math intrinsics, which `modules/math.nf` reads with `native use math;`.
pub fn math_module() -> NativeModule {
    NativeModule {
        name: MATH_NAME.to_owned(),
        members: MATH_FUNCTIONS
            .iter()
            .map(|(name, function)| (name.clone(), Member::Value(function.clone())))
            .collect(),
    }
}
