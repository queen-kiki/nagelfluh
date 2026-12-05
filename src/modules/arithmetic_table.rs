//! The entries of the arithmetic: the core operators on `Num` and the native math intrinsics
//! (`native use math;`), each with its name, how it computes, and whether it keeps `Int`.

use super::arithmetic::{Entry, Kind};

/// An entry whose result is a `Num`.
const fn float(name: &'static str, kind: Kind) -> Entry {
    Entry {
        name,
        kind,
        preserves_int: false,
        returns_int: false,
    }
}

/// An entry whose result is an `Int` where its arguments are.
const fn int_preserving(name: &'static str, kind: Kind) -> Entry {
    Entry {
        name,
        kind,
        preserves_int: true,
        returns_int: false,
    }
}

/// An entry whose result is always an `Int`.
const fn int_returning(name: &'static str, kind: Kind) -> Entry {
    Entry {
        name,
        kind,
        preserves_int: false,
        returns_int: true,
    }
}

/// Core operators on `Num` bound in `core_environment()`.
pub static OPERATORS: &[Entry] = &[
    int_preserving("add", Kind::Map2(|a, b| a + b)),
    int_preserving("sub", Kind::Map2(|a, b| a - b)),
    int_preserving("mul", Kind::Map2(|a, b| a * b)),
    float("div", Kind::Map2(|a, b| a / b)),
    int_preserving("neg", Kind::Map1(|a| -a)),
];

/// The native intrinsics `modules/math.nf` is written over (`native use math;`).
pub static MATH_INTRINSICS: &[Entry] = &[
    int_preserving("min", Kind::Map2(f32::min)),
    int_preserving("max", Kind::Map2(f32::max)),
    int_preserving("abs", Kind::Map1(f32::abs)),
    int_preserving("sign", Kind::Map1(sign)),
    float("sin", Kind::Map1(f32::sin)),
    float("cos", Kind::Map1(f32::cos)),
    float("tan", Kind::Map1(f32::tan)),
    float("asin", Kind::Map1(f32::asin)),
    float("acos", Kind::Map1(f32::acos)),
    float("atan", Kind::Map1(f32::atan)),
    // `atan2 y x`.
    float("atan2", Kind::Map2(f32::atan2)),
    float("sqrt", Kind::Map1(f32::sqrt)),
    float("pow", Kind::Map2(f32::powf)),
    float("exp", Kind::Map1(f32::exp)),
    float("log", Kind::Map1(f32::ln)),
    int_returning("floor", Kind::Map1(f32::floor)),
    // `count x`: the whole number at most `x`, at least 0.
    int_returning("count", Kind::Map1(|x| x.max(0.0).floor())),
    // `step edge x`: 1 where x >= edge, else 0.
    float(
        "step",
        Kind::Map2(|edge, x| if x >= edge { 1.0 } else { 0.0 }),
    ),
    float("length", Kind::Reduce1(|v| dot(v, v).sqrt())),
    float("dot", Kind::Reduce2(dot)),
];

fn sign(a: f32) -> f32 {
    if a == 0.0 { 0.0 } else { a.signum() }
}

fn dot(a: &[f32], b: &[f32]) -> f32 {
    a.iter().zip(b).map(|(a, b)| a * b).sum()
}
