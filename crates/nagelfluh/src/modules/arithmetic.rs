//! Arithmetic and vectors as a module: the component-wise functions, the reductions of vectors,
//! `normalize` and `count`, each a declaration with its typing rule, its CPU evaluation and its
//! WGSL, written against the glue crate like any host's module. The entries are in
//! `arithmetic_table.rs`; this file turns each shape of entry into a declaration.

use std::sync::Arc;

use nagelfluh_module::{
    ColourRole, Constant, Control, Declaration, Kind as DeclarationKind, Module, Parameter,
    RealisationError, Realisations, Type, TypingError, Value, Wgsl, Width,
};

use super::arithmetic_table::TABLE;

/// The name of this module.
pub const NAME: &str = "arithmetic";

/// Vectors have two to four components, as in WGSL.
pub const VECTOR_WIDTHS: std::ops::RangeInclusive<u32> = 2..=4;

/// How an entry computes and what it takes. Closed: the typing and computation of each shape are
/// spelled out here.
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

/// One entry of the table: its name, how it computes, whether it keeps `Nat` arguments `Nat`
/// (`+`, `*`), and its WGSL with `{0}`, `{1}`, `{2}` for the arguments.
#[derive(Debug)]
pub struct Entry {
    pub name: &'static str,
    pub kind: Kind,
    pub nat: bool,
    pub wgsl: &'static str,
}

impl Kind {
    fn arity(self) -> usize {
        match self {
            Kind::Map1(_) | Kind::Reduce1(_) | Kind::Vector1(_) | Kind::ToNat(_) => 1,
            Kind::Map2(_) | Kind::Reduce2(_) => 2,
            Kind::Map3(_) => 3,
        }
    }
}

/// The module of every entry in the table.
pub fn module() -> Module {
    Module {
        name: NAME.into(),
        requires: vec![],
        declarations: TABLE.iter().map(declaration).collect(),
    }
}

fn declaration(entry: &'static Entry) -> Declaration {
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
        typing: Some(Arc::new(move |types| typing(entry, types))),
        componentwise: matches!(entry.kind, Kind::Map1(_) | Kind::Map2(_) | Kind::Map3(_)),
        realisations: Realisations {
            fold: Some(compute.clone()),
            frame: Some(compute),
            pixel: Some(Wgsl {
                expression: entry.wgsl.into(),
                helper: None,
            }),
            ..Realisations::default()
        },
    };
    Declaration {
        name: entry.name.into(),
        kind: DeclarationKind::Constant(constant),
        tooltip: None,
        colour: ColourRole::Number,
    }
}

/// The result type: `Nat` for `Nat` arguments of `+` and `*`, and for `count`; otherwise by
/// the widths, a `Nat` counting as a `Num 1`. Widths that are not literals must be equal.
fn typing(entry: &Entry, types: &[Type]) -> Result<Type, TypingError> {
    if matches!(entry.kind, Kind::ToNat(_)) || (entry.nat && types.iter().all(|t| *t == Type::Nat))
    {
        return Ok(Type::Nat);
    }
    let widths: Vec<Width> = types
        .iter()
        .map(|t| match t {
            Type::Nat => Ok(Width::Literal(1)),
            Type::Num(width) => Ok(width.clone()),
            _ => Err(TypingError {
                expected: format!("{} takes numbers", entry.name),
            }),
        })
        .collect::<Result<_, _>>()?;
    let literal: Option<Vec<u32>> = widths
        .iter()
        .map(|w| {
            if let Width::Literal(n) = w {
                Some(*n)
            } else {
                None
            }
        })
        .collect();
    match literal {
        Some(literal) => result_width(entry.kind, &literal)
            .map(Type::num)
            .ok_or_else(|| {
                let sizes: Vec<String> = literal.iter().map(|w| w.to_string()).collect();
                TypingError {
                    expected: format!(
                        "{} takes no numbers of sizes {}",
                        entry.name,
                        sizes.join(", ")
                    ),
                }
            }),
        None => symbolic(entry, &widths),
    }
}

/// Widths written as variables: every argument not of width 1 has the same width, which is the
/// result's for a component-wise entry.
fn symbolic(entry: &Entry, widths: &[Width]) -> Result<Type, TypingError> {
    let wide: Vec<&Width> = widths.iter().filter(|w| **w != Width::Literal(1)).collect();
    if wide.iter().any(|w| *w != wide[0]) {
        return Err(TypingError {
            expected: format!("{} takes numbers of one size", entry.name),
        });
    }
    match entry.kind {
        Kind::Reduce1(_) | Kind::Reduce2(_) => Ok(Type::num(1)),
        _ => Ok(Type::Num(wide[0].clone())),
    }
}

/// The number of components of the result, given those of the arguments.
fn result_width(kind: Kind, widths: &[u32]) -> Option<u32> {
    if widths.len() != kind.arity() {
        return None;
    }
    match kind {
        Kind::ToNat(_) => (widths[0] == 1).then_some(1),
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

/// Computes an entry on numbers; a scalar argument repeats for every component.
fn apply(entry: &Entry, arguments: &[Value]) -> Result<Value, RealisationError> {
    let numbers: Vec<&[f32]> = arguments
        .iter()
        .enumerate()
        .map(|(index, a)| {
            a.numbers().ok_or_else(|| RealisationError::Argument {
                declaration: entry.name.into(),
                index,
                expected: "number".into(),
            })
        })
        .collect::<Result<_, _>>()?;
    let widths: Vec<u32> = numbers.iter().map(|a| a.len() as u32).collect();
    let width = result_width(entry.kind, &widths).ok_or_else(|| RealisationError::Failed {
        declaration: entry.name.into(),
        message: format!("sizes {widths:?}"),
    })? as usize;
    let at = |a: usize, i: usize| numbers[a][if numbers[a].len() == 1 { 0 } else { i }];
    let result = match entry.kind {
        Kind::Map1(f) => (0..width).map(|i| f(at(0, i))).collect(),
        Kind::Map2(f) => (0..width).map(|i| f(at(0, i), at(1, i))).collect(),
        Kind::Map3(f) => (0..width)
            .map(|i| f(at(0, i), at(1, i), at(2, i)))
            .collect(),
        Kind::Reduce1(f) => vec![f(numbers[0])],
        Kind::Reduce2(f) => vec![f(numbers[0], numbers[1])],
        Kind::Vector1(f) => f(numbers[0]),
        Kind::ToNat(f) => return Ok(Value::Nat(f(numbers[0][0]) as u64)),
    };
    Ok(Value::Number(result))
}
