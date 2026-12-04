//! The standard builtins. A table: one entry per builtin, nothing else.

use super::arithmetic::{Entry, Kind};

pub static TABLE: &[Entry] = &[
    Entry {
        name: "add",
        kind: Kind::Map2(|a, b| a + b),
        nat: true,
        wgsl: "({0} + {1})",
    },
    Entry {
        name: "sub",
        kind: Kind::Map2(|a, b| a - b),
        nat: false,
        wgsl: "({0} - {1})",
    },
    Entry {
        name: "mul",
        kind: Kind::Map2(|a, b| a * b),
        nat: true,
        wgsl: "({0} * {1})",
    },
    Entry {
        name: "div",
        kind: Kind::Map2(|a, b| a / b),
        nat: false,
        wgsl: "({0} / {1})",
    },
    Entry {
        name: "neg",
        kind: Kind::Map1(|a| -a),
        nat: false,
        wgsl: "(-{0})",
    },
    Entry {
        name: "min",
        kind: Kind::Map2(f32::min),
        nat: false,
        wgsl: "min({0}, {1})",
    },
    Entry {
        name: "max",
        kind: Kind::Map2(f32::max),
        nat: false,
        wgsl: "max({0}, {1})",
    },
    Entry {
        name: "abs",
        kind: Kind::Map1(f32::abs),
        nat: false,
        wgsl: "abs({0})",
    },
    Entry {
        name: "sign",
        kind: Kind::Map1(sign),
        nat: false,
        wgsl: "sign({0})",
    },
    Entry {
        name: "sin",
        kind: Kind::Map1(f32::sin),
        nat: false,
        wgsl: "sin({0})",
    },
    Entry {
        name: "cos",
        kind: Kind::Map1(f32::cos),
        nat: false,
        wgsl: "cos({0})",
    },
    Entry {
        name: "tan",
        kind: Kind::Map1(f32::tan),
        nat: false,
        wgsl: "tan({0})",
    },
    Entry {
        name: "asin",
        kind: Kind::Map1(f32::asin),
        nat: false,
        wgsl: "asin({0})",
    },
    Entry {
        name: "acos",
        kind: Kind::Map1(f32::acos),
        nat: false,
        wgsl: "acos({0})",
    },
    Entry {
        name: "atan",
        kind: Kind::Map1(f32::atan),
        nat: false,
        wgsl: "atan({0})",
    },
    // `atan2 y x`, as in WGSL.
    Entry {
        name: "atan2",
        kind: Kind::Map2(f32::atan2),
        nat: false,
        wgsl: "atan2({0}, {1})",
    },
    Entry {
        name: "sqrt",
        kind: Kind::Map1(f32::sqrt),
        nat: false,
        wgsl: "sqrt({0})",
    },
    Entry {
        name: "pow",
        kind: Kind::Map2(f32::powf),
        nat: false,
        wgsl: "pow({0}, {1})",
    },
    Entry {
        name: "exp",
        kind: Kind::Map1(f32::exp),
        nat: false,
        wgsl: "exp({0})",
    },
    Entry {
        name: "log",
        kind: Kind::Map1(f32::ln),
        nat: false,
        wgsl: "log({0})",
    },
    Entry {
        name: "floor",
        kind: Kind::Map1(f32::floor),
        nat: false,
        wgsl: "floor({0})",
    },
    Entry {
        name: "fract",
        kind: Kind::Map1(|a| a - a.floor()),
        nat: false,
        wgsl: "fract({0})",
    },
    // Floored, as GLSL's `mod`; WGSL's `%` truncates.
    Entry {
        name: "mod",
        kind: Kind::Map2(|a, b| a - b * (a / b).floor()),
        nat: false,
        wgsl: "({0} - {1} * floor({0} / {1}))",
    },
    // `count x`: the whole number below `x`, at least 0, as a `Nat`: a loop count from a
    // frame-stage value.
    Entry {
        name: "count",
        kind: Kind::ToNat(|x| x.max(0.0).floor()),
        nat: false,
        wgsl: "floor(max({0}, 0.0))",
    },
    // `step edge x`: 1 where x >= edge, else 0, as in WGSL.
    Entry {
        name: "step",
        kind: Kind::Map2(|edge, x| if x >= edge { 1.0 } else { 0.0 }),
        nat: false,
        wgsl: "step({0}, {1})",
    },
    Entry {
        name: "clamp",
        kind: Kind::Map3(|x, lo, hi| x.max(lo).min(hi)),
        nat: false,
        wgsl: "clamp({0}, {1}, {2})",
    },
    Entry {
        name: "mix",
        kind: Kind::Map3(|a, b, s| a + (b - a) * s),
        nat: false,
        wgsl: "mix({0}, {1}, {2})",
    },
    // `smoothstep edge0 edge1 x`, as in WGSL.
    Entry {
        name: "smoothstep",
        kind: Kind::Map3(smoothstep),
        nat: false,
        wgsl: "smoothstep({0}, {1}, {2})",
    },
    Entry {
        name: "length",
        kind: Kind::Reduce1(|v| dot(v, v).sqrt()),
        nat: false,
        wgsl: "length({0})",
    },
    Entry {
        name: "dot",
        kind: Kind::Reduce2(dot),
        nat: false,
        wgsl: "dot({0}, {1})",
    },
    Entry {
        name: "normalize",
        kind: Kind::Vector1(normalize),
        nat: false,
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
