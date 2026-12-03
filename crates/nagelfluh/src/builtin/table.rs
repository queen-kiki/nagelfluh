//! The standard builtins. A table: one entry per builtin, nothing else.

use super::{Builtin, Kind};

pub static STANDARD: &[Builtin] = &[
    Builtin {
        name: "add",
        kind: Kind::Map2(|a, b| a + b),
        wgsl: "({0} + {1})",
    },
    Builtin {
        name: "sub",
        kind: Kind::Map2(|a, b| a - b),
        wgsl: "({0} - {1})",
    },
    Builtin {
        name: "mul",
        kind: Kind::Map2(|a, b| a * b),
        wgsl: "({0} * {1})",
    },
    Builtin {
        name: "div",
        kind: Kind::Map2(|a, b| a / b),
        wgsl: "({0} / {1})",
    },
    Builtin {
        name: "neg",
        kind: Kind::Map1(|a| -a),
        wgsl: "(-{0})",
    },
    Builtin {
        name: "min",
        kind: Kind::Map2(f32::min),
        wgsl: "min({0}, {1})",
    },
    Builtin {
        name: "max",
        kind: Kind::Map2(f32::max),
        wgsl: "max({0}, {1})",
    },
    Builtin {
        name: "abs",
        kind: Kind::Map1(f32::abs),
        wgsl: "abs({0})",
    },
    Builtin {
        name: "sign",
        kind: Kind::Map1(sign),
        wgsl: "sign({0})",
    },
    Builtin {
        name: "sin",
        kind: Kind::Map1(f32::sin),
        wgsl: "sin({0})",
    },
    Builtin {
        name: "cos",
        kind: Kind::Map1(f32::cos),
        wgsl: "cos({0})",
    },
    Builtin {
        name: "tan",
        kind: Kind::Map1(f32::tan),
        wgsl: "tan({0})",
    },
    Builtin {
        name: "asin",
        kind: Kind::Map1(f32::asin),
        wgsl: "asin({0})",
    },
    Builtin {
        name: "acos",
        kind: Kind::Map1(f32::acos),
        wgsl: "acos({0})",
    },
    Builtin {
        name: "atan",
        kind: Kind::Map1(f32::atan),
        wgsl: "atan({0})",
    },
    // `atan2 y x`, as in WGSL.
    Builtin {
        name: "atan2",
        kind: Kind::Map2(f32::atan2),
        wgsl: "atan2({0}, {1})",
    },
    Builtin {
        name: "sqrt",
        kind: Kind::Map1(f32::sqrt),
        wgsl: "sqrt({0})",
    },
    Builtin {
        name: "pow",
        kind: Kind::Map2(f32::powf),
        wgsl: "pow({0}, {1})",
    },
    Builtin {
        name: "exp",
        kind: Kind::Map1(f32::exp),
        wgsl: "exp({0})",
    },
    Builtin {
        name: "log",
        kind: Kind::Map1(f32::ln),
        wgsl: "log({0})",
    },
    Builtin {
        name: "floor",
        kind: Kind::Map1(f32::floor),
        wgsl: "floor({0})",
    },
    Builtin {
        name: "fract",
        kind: Kind::Map1(|a| a - a.floor()),
        wgsl: "fract({0})",
    },
    // Floored, as GLSL's `mod`; WGSL's `%` truncates.
    Builtin {
        name: "mod",
        kind: Kind::Map2(|a, b| a - b * (a / b).floor()),
        wgsl: "({0} - {1} * floor({0} / {1}))",
    },
    // `step edge x`: 1 where x >= edge, else 0, as in WGSL.
    Builtin {
        name: "step",
        kind: Kind::Map2(|edge, x| if x >= edge { 1.0 } else { 0.0 }),
        wgsl: "step({0}, {1})",
    },
    Builtin {
        name: "clamp",
        kind: Kind::Map3(|x, lo, hi| x.max(lo).min(hi)),
        wgsl: "clamp({0}, {1}, {2})",
    },
    Builtin {
        name: "mix",
        kind: Kind::Map3(|a, b, s| a + (b - a) * s),
        wgsl: "mix({0}, {1}, {2})",
    },
    // `smoothstep edge0 edge1 x`, as in WGSL.
    Builtin {
        name: "smoothstep",
        kind: Kind::Map3(smoothstep),
        wgsl: "smoothstep({0}, {1}, {2})",
    },
    Builtin {
        name: "length",
        kind: Kind::Reduce1(|v| dot(v, v).sqrt()),
        wgsl: "length({0})",
    },
    Builtin {
        name: "dot",
        kind: Kind::Reduce2(dot),
        wgsl: "dot({0}, {1})",
    },
    Builtin {
        name: "normalize",
        kind: Kind::Vector1(normalize),
        wgsl: "normalize({0})",
    },
];

fn sign(a: f32) -> f32 {
    if a == 0.0 { 0.0 } else { a.signum() }
}

fn smoothstep(edge0: f32, edge1: f32, x: f32) -> f32 {
    let s = ((x - edge0) / (edge1 - edge0)).clamp(0.0, 1.0);
    s * s * (3.0 - 2.0 * s)
}

fn dot(a: &[f32], b: &[f32]) -> f32 {
    a.iter().zip(b).map(|(a, b)| a * b).sum()
}

fn normalize(v: &[f32]) -> Vec<f32> {
    let length = dot(v, v).sqrt();
    v.iter().map(|x| x / length).collect()
}
