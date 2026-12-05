//! Arithmetic and vectors as a module: the component-wise functions, the reductions of vectors
//! and `normalize`, each a declaration with its widths, its CPU evaluation and its WGSL, written
//! against the glue crate like any host's module. The entries are in `arithmetic_table.rs`; this
//! file turns each shape of entry into a declaration.

use std::sync::Arc;

use nagelfluh_module::{
    Constant, Control, Declaration, Kind as DeclarationKind, Module, Parameter, RealisationError,
    Realisations, Type, Value, Wgsl,
};

pub use super::arithmetic_table::GROUPS;
use super::arithmetic_table::{MATH_INTRINSICS, OPERATORS};

/// The name of the core operators module.
pub const NAME: &str = "arithmetic";
/// The name of the native math intrinsics module.
pub const MATH_NAME: &str = "math";

/// Vectors have two to four components, as in WGSL.
pub const VECTOR_WIDTHS: std::ops::RangeInclusive<usize> = 2..=4;

/// How an entry computes and what it takes. Closed: the widths and computation of each shape are
/// spelled out here. Each computes in f32, as the shader does, so a value folded or computed per
/// frame on the CPU is the number the GPU would compute; the module interface carries f64, and
/// [`apply`] rounds the arguments to f32 and widens the exact f32 result.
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

/// One entry of the table: its name, how it computes, and its WGSL with `{0}`, `{1}`, `{2}` for
/// the arguments.
#[derive(Debug)]
pub struct Entry {
    pub name: &'static str,
    pub kind: Kind,
    pub wgsl: &'static str,
    pub wgsl_int: Option<&'static str>,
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

/// The core operators on `Num` (`add`, `sub`, `mul`, `div`, `neg`).
pub fn module() -> Module {
    Module {
        name: NAME.into(),
        requires: vec![],
        declarations: OPERATORS
            .iter()
            .map(|entry| declaration(entry, false))
            .collect(),
    }
}

/// The native math intrinsics, used by `modules/math.nf` via `native use math;`.
pub fn math_module() -> Module {
    Module {
        name: MATH_NAME.into(),
        requires: vec![],
        declarations: MATH_INTRINSICS
            .iter()
            .map(|entry| declaration(entry, true))
            .collect(),
    }
}

fn declaration(entry: &'static Entry, intrinsic: bool) -> Declaration {
    const NAMES: [&str; 3] = ["a", "b", "c"];
    let parameters = (0..entry.kind.arity())
        .map(|i| Parameter {
            name: NAMES[i].into(),
            ty: Type::num(1),
            control: Control::default(),
        })
        .collect();
    let compute: nagelfluh_module::Compute = Arc::new(move |arguments| apply(entry, arguments));
    let constant = Constant {
        parameters,
        result: Type::num(1),
        widths: Some(Arc::new(move |widths| result_width(entry.kind, widths))),
        componentwise: matches!(entry.kind, Kind::Map1(_) | Kind::Map2(_) | Kind::Map3(_)),
        realisations: Realisations {
            fold: Some(compute.clone()),
            frame: Some(compute),
            pixel: Some(Wgsl {
                expression: entry.wgsl.into(),
                helper: None,
            }),
            pixel_int: entry.wgsl_int.map(|expression| Wgsl {
                expression: expression.into(),
                helper: None,
            }),
            preserves_int: entry.preserves_int,
            returns_int: entry.returns_int,
            intrinsic,
            ..Realisations::default()
        },
    };
    Declaration {
        name: entry.name.into(),
        kind: DeclarationKind::Constant(constant),
        tooltip: None,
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
fn apply(entry: &Entry, arguments: &[Value]) -> Result<Value, RealisationError> {
    let numbers: Vec<Vec<f32>> = arguments
        .iter()
        .enumerate()
        .map(|(index, a)| {
            a.numbers()
                .map(|n| n.iter().map(|&x| x as f32).collect())
                .ok_or_else(|| RealisationError::Argument {
                    declaration: entry.name.into(),
                    index,
                    expected: "number".into(),
                })
        })
        .collect::<Result<_, _>>()?;
    let widths: Vec<usize> = numbers.iter().map(|a| a.len()).collect();
    let width = result_width(entry.kind, &widths).ok_or_else(|| RealisationError::Failed {
        declaration: entry.name.into(),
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
    Ok(Value::Number(result.into_iter().map(f64::from).collect()))
}
