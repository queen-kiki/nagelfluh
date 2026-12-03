//! Arithmetic builtins: one symbol, `Prim`, over an open registry of `Builtin` entries.
//!
//! A `Prim` node fires when its children are numbers (folding), distributes over tuples when it
//! acts component by component, and stays stuck otherwise. The same entry evaluates on the CPU,
//! spells itself in WGSL and states its typing, so adding a builtin is one entry in `table.rs`.
//! Knows the kernel, not the residual program or WGSL emission.

mod table;

use std::fmt::{self, Formatter};

use crate::kernel::{Float, Hint, Int, Lam, Param, Symbol, Term, Tup};

pub use table::STANDARD;

/// How a builtin computes and what it takes. Closed: the typing and folding of each shape are
/// spelled out here, and every builtin has one of them.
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

/// One builtin: its name in the source, how it computes, and its WGSL spelling, a template in
/// which `{0}`, `{1}`, `{2}` stand for the arguments.
#[derive(Debug)]
pub struct Builtin {
    pub name: &'static str,
    pub kind: Kind,
    pub wgsl: &'static str,
}

/// Why the arguments of a builtin do not fit it.
#[derive(Debug, Clone, PartialEq)]
pub struct Mismatch {
    pub widths: Vec<usize>,
}

/// Vectors have two to four components, as in WGSL.
pub const VECTOR_WIDTHS: std::ops::RangeInclusive<usize> = 2..=4;

impl Builtin {
    pub fn arity(&self) -> usize {
        match self.kind {
            Kind::Map1(_) | Kind::Reduce1(_) | Kind::Vector1(_) => 1,
            Kind::Map2(_) | Kind::Reduce2(_) => 2,
            Kind::Map3(_) => 3,
        }
    }

    pub fn is_componentwise(&self) -> bool {
        matches!(self.kind, Kind::Map1(_) | Kind::Map2(_) | Kind::Map3(_))
    }

    /// The number of components of the result, given those of the arguments.
    pub fn result_width(&self, widths: &[usize]) -> Result<usize, Mismatch> {
        let mismatch = || Mismatch {
            widths: widths.to_vec(),
        };
        if widths.len() != self.arity() {
            return Err(mismatch());
        }
        match self.kind {
            Kind::Map1(_) | Kind::Map2(_) | Kind::Map3(_) => {
                let width = widths.iter().copied().max().unwrap_or(1);
                let fits = widths.iter().all(|&w| w == 1 || w == width);
                fits.then_some(width).ok_or_else(mismatch)
            }
            Kind::Reduce1(_) => VECTOR_WIDTHS
                .contains(&widths[0])
                .then_some(1)
                .ok_or_else(mismatch),
            Kind::Reduce2(_) => (VECTOR_WIDTHS.contains(&widths[0]) && widths[0] == widths[1])
                .then_some(1)
                .ok_or_else(mismatch),
            Kind::Vector1(_) => VECTOR_WIDTHS
                .contains(&widths[0])
                .then_some(widths[0])
                .ok_or_else(mismatch),
        }
    }

    /// Computes the builtin on numbers. The one evaluation used for folding and on the CPU.
    pub fn apply(&self, arguments: &[&[f32]]) -> Result<Vec<f32>, Mismatch> {
        let widths: Vec<usize> = arguments.iter().map(|a| a.len()).collect();
        let width = self.result_width(&widths)?;
        // A scalar argument repeats for every component.
        let at = |a: usize, i: usize| arguments[a][if arguments[a].len() == 1 { 0 } else { i }];
        Ok(match self.kind {
            Kind::Map1(f) => (0..width).map(|i| f(at(0, i))).collect(),
            Kind::Map2(f) => (0..width).map(|i| f(at(0, i), at(1, i))).collect(),
            Kind::Map3(f) => (0..width)
                .map(|i| f(at(0, i), at(1, i), at(2, i)))
                .collect(),
            Kind::Reduce1(f) => vec![f(arguments[0])],
            Kind::Reduce2(f) => vec![f(arguments[0], arguments[1])],
            Kind::Vector1(f) => f(arguments[0]),
        })
    }

    /// The builtin as a closed term: λs around a `Prim` node, so it applies one argument at a
    /// time like any function.
    pub fn term(&'static self, hint: Hint) -> Term {
        let arity = self.arity();
        let params = (0..arity)
            .rev()
            .map(|k| Term::new(Param(k as i32), ()))
            .collect();
        let node = Term::new(
            Prim {
                builtin: self,
                hint: hint.clone(),
            },
            params,
        );
        (0..arity).fold(node, |body, _| Term::new(Lam(hint.clone()), body))
    }
}

/// The builtins a source can name. Open: a caller may add its own.
#[derive(Clone, Debug)]
pub struct Builtins(Vec<&'static Builtin>);

impl Builtins {
    pub fn standard() -> Self {
        Builtins(STANDARD.iter().collect())
    }

    pub fn with(mut self, builtin: &'static Builtin) -> Self {
        self.0.push(builtin);
        self
    }

    /// The only lookup by name. A later entry shadows an earlier one.
    pub fn get(&self, name: &str) -> Option<&'static Builtin> {
        self.0.iter().rev().find(|b| b.name == name).copied()
    }
}

/// A builtin applied to its arguments.
#[derive(Clone, Debug)]
pub struct Prim {
    pub builtin: &'static Builtin,
    pub hint: Hint,
}

impl PartialEq for Prim {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.builtin, other.builtin)
    }
}

impl Symbol for Prim {
    type Children = Vec<Term>;

    /// Folds when every argument is a number or a tuple of numbers; distributes a component-wise
    /// builtin over tuple arguments. Looks at the elements of a tuple argument as well as at the
    /// argument: each is taken to weak head normal form, so a stuck node stays stuck when its
    /// children are reduced.
    fn rule(&self, children: Vec<Term>) -> Result<Term, Vec<Term>> {
        let children: Vec<Term> = children.into_iter().map(Term::whnf).collect();
        if let Some(values) = children.iter().map(numbers).collect::<Option<Vec<_>>>() {
            let arguments: Vec<&[f32]> = values.iter().map(Vec::as_slice).collect();
            return match self.builtin.apply(&arguments) {
                Ok(result) => Ok(number_term(&result)),
                Err(_) => Err(children),
            };
        }
        if self.builtin.is_componentwise()
            && let Some(spread) = self.distribute(&children)
        {
            return Ok(spread);
        }
        Err(children)
    }

    fn display(&self, children: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}(", self.builtin.name)?;
        for (i, c) in children.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{c}")?;
        }
        write!(f, ")")
    }
}

impl Prim {
    /// `add (a, b) (c, d)` to `(add a c, add b d)`; a non-tuple argument goes to every
    /// component. `None` when no argument is a tuple or the tuples differ in size.
    fn distribute(&self, children: &[Term]) -> Option<Term> {
        let tuples: Vec<Option<&Vec<Term>>> = children
            .iter()
            .map(|c| c.get::<Tup>().map(|(_, e)| e))
            .collect();
        let width = tuples.iter().flatten().map(|e| e.len()).next()?;
        if width == 0 || tuples.iter().flatten().any(|e| e.len() != width) {
            return None;
        }
        let component = |i: usize| {
            let arguments = children
                .iter()
                .zip(&tuples)
                .map(|(c, t)| t.map_or_else(|| c.clone(), |e| e[i].clone()))
                .collect();
            Term::new(self.clone(), arguments)
        };
        Some(Term::new(Tup, (0..width).map(component).collect()))
    }
}

/// The numbers a term in weak head normal form stands for: one for a number, one per element
/// for a tuple of numbers.
fn numbers(term: &Term) -> Option<Vec<f32>> {
    if let Some(x) = number(term) {
        return Some(vec![x]);
    }
    let (_, elements) = term.get::<Tup>()?;
    if elements.is_empty() {
        return None;
    }
    elements.iter().map(|e| number(&e.clone().whnf())).collect()
}

/// A `Float`, or an `Int` read as one.
pub fn number(term: &Term) -> Option<f32> {
    if let Some((Float(x), _)) = term.get::<Float>() {
        return Some(*x);
    }
    term.get::<Int>().map(|(Int(i), _)| *i as f32)
}

fn number_term(values: &[f32]) -> Term {
    let float = |x: &f32| Term::new(Float(*x), ());
    match values {
        [x] => float(x),
        _ => Term::new(Tup, values.iter().map(float).collect()),
    }
}
