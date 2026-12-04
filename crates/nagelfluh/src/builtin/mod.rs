//! Arithmetic builtins: one symbol, `Prim`, over an open registry of `Builtin` entries.
//!
//! A `Prim` node fires when its children are numbers (folding), distributes over tuples when it
//! acts component by component, and stays stuck otherwise. The same entry evaluates on the CPU,
//! spells itself in WGSL and states its typing, so adding a builtin is one entry in `table.rs`.
//! Knows the kernel, not the residual program or WGSL emission.
//! Over 300 lines: the one symbol of all builtins with its folding, distribution and typing rule.

mod table;

use std::{
    fmt::{self, Formatter},
    ops::Range,
    sync::Arc,
};

use crate::kernel::{
    AppliedTyping, Checker, Float, Hint, Int, Lam, NatType, Param, Poly, Symbol, Term, Tup,
    TypeError, literal_width, nat_type, num_type, width_of,
};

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
    /// A scalar to a `Nat`.
    ToNat(fn(f32) -> f32),
}

/// One builtin: its name in the source, how it computes, and its WGSL spelling, a template in
/// which `{0}`, `{1}`, `{2}` stand for the arguments.
#[derive(Debug)]
pub struct Builtin {
    pub name: &'static str,
    pub kind: Kind,
    /// Whether it keeps `Nat` when every argument is a `Nat` (`+`, `*`); otherwise a `Nat`
    /// argument counts as a `Num 1`.
    pub nat: bool,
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
            Kind::Map1(_) | Kind::Reduce1(_) | Kind::Vector1(_) | Kind::ToNat(_) => 1,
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
            Kind::ToNat(_) => (widths[0] == 1).then_some(1).ok_or_else(mismatch),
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
            Kind::ToNat(f) => vec![f(arguments[0][0])],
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
        let function = (0..arity).fold(node, |body, _| Term::new(Lam(hint.clone()), body));
        Poly::term(Arc::new(Typing(self)), function, hint)
    }

    /// Whether its result is a `Nat` for these argument types.
    fn gives_nat(&self, types: &[Term]) -> bool {
        let all_nat = types.iter().all(|t| t.get::<NatType>().is_some());
        matches!(self.kind, Kind::ToNat(_)) || (self.nat && all_nat)
    }
}

/// A builtin's typing rule: the result type from the argument types. A `Nat` argument counts as
/// a `Num 1`. Widths that are not literals must be equal.
#[derive(Debug)]
struct Typing(&'static Builtin);

impl AppliedTyping for Typing {
    fn name(&self) -> &str {
        self.0.name
    }

    fn arity(&self) -> usize {
        self.0.arity()
    }

    fn infer(&self, arguments: &[Term], cx: &mut Checker) -> Result<Term, TypeError> {
        let types = arguments
            .iter()
            .map(|a| cx.infer(a))
            .collect::<Result<Vec<_>, _>>()?;
        if self.0.gives_nat(&types) {
            if let Kind::ToNat(_) = self.0.kind {
                cx.check(&arguments[0], &num_type(1))?;
            }
            return Ok(nat_type());
        }
        let mut widths = Vec::new();
        for ty in &types {
            let Some(width) = width_of(ty) else {
                return Err(cx.mismatch(&"a number", &cx.show(ty)));
            };
            widths.push(width);
        }
        match widths
            .iter()
            .map(literal_width)
            .collect::<Option<Vec<i64>>>()
        {
            Some(literal) => {
                let literal: Vec<usize> = literal.iter().map(|&w| w as usize).collect();
                let width = self.0.result_width(&literal).map_err(|_| {
                    let sizes: Vec<String> = literal.iter().map(|w| w.to_string()).collect();
                    let sizes = sizes.join(", ");
                    cx.error(format!("{} takes no numbers of sizes {sizes}", self.0.name))
                })?;
                Ok(num_type(width as i64))
            }
            None => self.symbolic(&types, &widths, cx),
        }
    }
}

impl Typing {
    /// Widths written as variables: every argument not of width 1 has the same type, which is
    /// the result's for a component-wise builtin.
    fn symbolic(
        &self,
        types: &[Term],
        widths: &[Term],
        cx: &mut Checker,
    ) -> Result<Term, TypeError> {
        let wide: Vec<&Term> = types
            .iter()
            .zip(widths)
            .filter(|(_, w)| literal_width(w) != Some(1))
            .map(|(t, _)| t)
            .collect();
        for ty in &wide[1..] {
            cx.convert(ty, wide[0])?;
        }
        match self.0.kind {
            Kind::Reduce1(_) | Kind::Reduce2(_) => Ok(num_type(1)),
            _ => Ok(wide[0].clone()),
        }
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
            let whole = self.builtin.nat && children.iter().all(|c| c.get::<Int>().is_some());
            let whole = whole || matches!(self.builtin.kind, Kind::ToNat(_));
            return match self.builtin.apply(&arguments) {
                Ok(result) if whole => Ok(Term::new(Int(result[0] as i64), ())),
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

    fn span(&self) -> Option<Range<usize>> {
        self.hint.span.clone()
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
