//! Core operators on `Num` and the minimal native math intrinsics (`native use math;`).

use super::arithmetic::{Entry, Kind};

/// The core builtins in the groups an editor lists them in, each builtin in one.
pub static GROUPS: &[(&str, &[&str])] = &[("Arithmetic", &["add", "sub", "mul", "div", "neg"])];

const fn float(name: &'static str, kind: Kind, wgsl: &'static str) -> Entry {
    Entry {
        name,
        kind,
        wgsl,
        wgsl_int: None,
        preserves_int: false,
        returns_int: false,
    }
}

const fn int_preserving(
    name: &'static str,
    kind: Kind,
    wgsl: &'static str,
    wgsl_int: Option<&'static str>,
) -> Entry {
    Entry {
        name,
        kind,
        wgsl,
        wgsl_int,
        preserves_int: true,
        returns_int: false,
    }
}

const fn int_returning(name: &'static str, kind: Kind, wgsl: &'static str) -> Entry {
    Entry {
        name,
        kind,
        wgsl,
        wgsl_int: None,
        preserves_int: false,
        returns_int: true,
    }
}

/// Core operators on `Num` bound in `core_environment()`.
pub static OPERATORS: &[Entry] = &[
    int_preserving("add", Kind::Map2(|a, b| a + b), "({0} + {1})", None),
    int_preserving("sub", Kind::Map2(|a, b| a - b), "({0} - {1})", None),
    int_preserving("mul", Kind::Map2(|a, b| a * b), "({0} * {1})", None),
    float("div", Kind::Map2(|a, b| a / b), "({0} / {1})"),
    int_preserving("neg", Kind::Map1(|a| -a), "(-{0})", None),
];

/// Minimal native intrinsics backing `modules/math.nf` (`native use math;`).
pub static MATH_INTRINSICS: &[Entry] = &[
    int_preserving("min", Kind::Map2(f32::min), "min({0}, {1})", None),
    int_preserving("max", Kind::Map2(f32::max), "max({0}, {1})", None),
    int_preserving("abs", Kind::Map1(f32::abs), "abs({0})", None),
    int_preserving("sign", Kind::Map1(sign), "sign({0})", None),
    float("sin", Kind::Map1(f32::sin), "sin({0})"),
    float("cos", Kind::Map1(f32::cos), "cos({0})"),
    float("tan", Kind::Map1(f32::tan), "tan({0})"),
    float("asin", Kind::Map1(f32::asin), "asin({0})"),
    float("acos", Kind::Map1(f32::acos), "acos({0})"),
    float("atan", Kind::Map1(f32::atan), "atan({0})"),
    // `atan2 y x`, as in WGSL.
    float("atan2", Kind::Map2(f32::atan2), "atan2({0}, {1})"),
    float("sqrt", Kind::Map1(f32::sqrt), "sqrt({0})"),
    float("pow", Kind::Map2(f32::powf), "pow({0}, {1})"),
    float("exp", Kind::Map1(f32::exp), "exp({0})"),
    float("log", Kind::Map1(f32::ln), "log({0})"),
    int_returning("floor", Kind::Map1(f32::floor), "floor({0})"),
    // `count x`: the whole number below `x`, at least 0: a loop count from a frame-stage value.
    int_returning(
        "count",
        Kind::Map1(|x| x.max(0.0).floor()),
        "floor(max({0}, 0.0))",
    ),
    // `step edge x`: 1 where x >= edge, else 0, as in WGSL.
    float(
        "step",
        Kind::Map2(|edge, x| if x >= edge { 1.0 } else { 0.0 }),
        "step({0}, {1})",
    ),
    float("length", Kind::Reduce1(|v| dot(v, v).sqrt()), "length({0})"),
    float("dot", Kind::Reduce2(dot), "dot({0}, {1})"),
];

fn sign(a: f32) -> f32 {
    if a == 0.0 { 0.0 } else { a.signum() }
}

fn dot(a: &[f32], b: &[f32]) -> f32 {
    a.iter().zip(b).map(|(a, b)| a * b).sum()
}

#[cfg(test)]
mod tests {
    use super::{GROUPS, OPERATORS};

    #[test]
    fn every_builtin_is_in_one_group() {
        let grouped: Vec<&str> = GROUPS
            .iter()
            .flat_map(|(_, names)| names.iter().copied())
            .collect();
        for entry in OPERATORS {
            let times = grouped.iter().filter(|name| **name == entry.name).count();
            assert_eq!(times, 1, "{}", entry.name);
        }
        assert_eq!(grouped.len(), OPERATORS.len());
    }
}
