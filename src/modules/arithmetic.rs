//! Arithmetic and vectors: the core operators and the native math intrinsics, each a builtin
//! computed in f32 as a shader computes, so a number the kernel folds is the number a shader
//! would give (`tests/single.rs`). The entries are in `arithmetic_table.rs`; this file turns each
//! shape of entry into a builtin.

use std::sync::Arc;

use crate::{
    kernel::{Primitive, PrimitiveError, Term, builtin},
    native::{Member, NativeModule},
};

use super::arithmetic_table::{MATH_INTRINSICS, OPERATORS};

/// The name of the native math intrinsics module.
pub const MATH_NAME: &str = "math";

/// Vectors have two to four components, as in a shader.
pub const VECTOR_WIDTHS: std::ops::RangeInclusive<usize> = 2..=4;

/// How an entry computes and what it takes. Closed: the widths and computation of each shape are
/// spelled out here. Each computes in f32; a builtin takes and gives f64, so [`apply`] rounds the
/// arguments to f32 and widens the exact f32 result.
#[derive(Clone, Copy, Debug)]
pub enum Kind {
    /// Component by component; a scalar argument is used for every component.
    Map1(fn(f32) -> f32),
    Map2(fn(f32, f32) -> f32),
    Map3(fn(f32, f32, f32) -> f32),
    /// A vector to a scalar.
    Reduce1(fn(&[f32]) -> f32),
    /// Two vectors of the same size to a scalar.
    Reduce2(fn(&[f32], &[f32]) -> f32),
    /// A vector to a vector of the same size.
    Vector1(fn(&[f32]) -> Vec<f32>),
}

/// One entry of the table: its name, how it computes, and whether it keeps `Int`.
#[derive(Debug)]
pub struct Entry {
    pub name: &'static str,
    pub kind: Kind,
    pub preserves_int: bool,
    pub returns_int: bool,
}

impl Kind {
    fn arity(self) -> usize {
        match self {
            Kind::Map1(_) | Kind::Reduce1(_) | Kind::Vector1(_) => 1,
            Kind::Map2(_) | Kind::Reduce2(_) => 2,
            Kind::Map3(_) => 3,
        }
    }
}

/// An entry of the table as the primitive of a builtin.
#[derive(Debug)]
struct Arithmetic(&'static Entry);

impl Primitive for Arithmetic {
    fn name(&self) -> &str {
        self.0.name
    }

    fn arity(&self) -> usize {
        self.0.kind.arity()
    }

    fn componentwise(&self) -> bool {
        matches!(self.0.kind, Kind::Map1(_) | Kind::Map2(_) | Kind::Map3(_))
    }

    fn result_width(&self, widths: &[usize]) -> Option<usize> {
        result_width(self.0.kind, widths)
    }

    fn compute(&self, arguments: &[Vec<f64>]) -> Result<Vec<f64>, PrimitiveError> {
        apply(self.0, arguments)
    }

    fn preserves_int(&self) -> bool {
        self.0.preserves_int
    }

    fn returns_int(&self) -> bool {
        self.0.returns_int
    }
}

/// The core operators on `Num`, `add`, `sub`, `mul`, `div` and `neg`, each by its name.
pub fn operators() -> Vec<(String, Term)> {
    let builtin_of = |entry: &'static Entry| builtin(Arc::new(Arithmetic(entry)));
    OPERATORS
        .iter()
        .map(|entry| (entry.name.to_owned(), builtin_of(entry)))
        .collect()
}

/// The native math intrinsics, which `modules/math.nf` reads with `native use math;`.
pub fn math_module() -> NativeModule {
    let member = |entry: &'static Entry| Member::Builtin(Arc::new(Arithmetic(entry)));
    NativeModule {
        name: MATH_NAME.to_owned(),
        members: MATH_INTRINSICS
            .iter()
            .map(|entry| (entry.name.to_owned(), member(entry)))
            .collect(),
    }
}

/// The number of components of the result, given those of the arguments.
fn result_width(kind: Kind, widths: &[usize]) -> Option<usize> {
    if widths.len() != kind.arity() {
        return None;
    }
    match kind {
        Kind::Map1(_) | Kind::Map2(_) | Kind::Map3(_) => {
            let width = widths.iter().copied().max().unwrap_or(1);
            widths
                .iter()
                .all(|&w| w == 1 || w == width)
                .then_some(width)
        }
        Kind::Reduce1(_) => VECTOR_WIDTHS.contains(&widths[0]).then_some(1),
        Kind::Reduce2(_) => {
            (VECTOR_WIDTHS.contains(&widths[0]) && widths[0] == widths[1]).then_some(1)
        }
        Kind::Vector1(_) => VECTOR_WIDTHS.contains(&widths[0]).then_some(widths[0]),
    }
}

/// Computes an entry on numbers in f32; a scalar argument repeats for every component.
fn apply(entry: &Entry, arguments: &[Vec<f64>]) -> Result<Vec<f64>, PrimitiveError> {
    let numbers: Vec<Vec<f32>> = arguments
        .iter()
        .map(|argument| argument.iter().map(|&x| x as f32).collect())
        .collect();
    let widths: Vec<usize> = numbers.iter().map(Vec::len).collect();
    let width = result_width(entry.kind, &widths).ok_or_else(|| PrimitiveError {
        name: entry.name.into(),
        message: format!("sizes {widths:?}"),
    })?;
    let at = |a: usize, i: usize| numbers[a][if numbers[a].len() == 1 { 0 } else { i }];
    let result: Vec<f32> = match entry.kind {
        Kind::Map1(f) => (0..width).map(|i| f(at(0, i))).collect(),
        Kind::Map2(f) => (0..width).map(|i| f(at(0, i), at(1, i))).collect(),
        Kind::Map3(f) => (0..width)
            .map(|i| f(at(0, i), at(1, i), at(2, i)))
            .collect(),
        Kind::Reduce1(f) => vec![f(&numbers[0])],
        Kind::Reduce2(f) => vec![f(&numbers[0], &numbers[1])],
        Kind::Vector1(f) => f(&numbers[0]),
    };
    Ok(result.into_iter().map(f64::from).collect())
}
