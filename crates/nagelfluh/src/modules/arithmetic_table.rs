//! The standard builtins. A table: one entry per builtin, and the groups an editor lists them
//! in, nothing else.

use super::arithmetic::{Entry, Kind};

/// The builtins in the groups an editor lists them in, each builtin in one.
pub static GROUPS: &[(&str, &[&str])] = &[
    (
        "Arithmetic",
        &[
            "add", "sub", "mul", "div", "neg", "mod", "pow", "sqrt", "exp", "log",
        ],
    ),
    (
        "Trigonometry",
        &["sin", "cos", "tan", "asin", "acos", "atan", "atan2"],
    ),
    ("Limits", &["min", "max", "clamp", "abs", "sign", "step"]),
    ("Rounding", &["floor", "fract", "count"]),
    ("Blending", &["mix", "smoothstep"]),
    ("Vectors", &["length", "dot", "normalize"]),
];

pub static TABLE: &[Entry] = &[
    Entry {
        name: "add",
        kind: Kind::Map2(|a, b| a + b),
        wgsl: "({0} + {1})",
    },
    Entry {
        name: "sub",
        kind: Kind::Map2(|a, b| a - b),
        wgsl: "({0} - {1})",
    },
    Entry {
        name: "mul",
        kind: Kind::Map2(|a, b| a * b),
        wgsl: "({0} * {1})",
    },
    Entry {
        name: "div",
        kind: Kind::Map2(|a, b| a / b),
        wgsl: "({0} / {1})",
    },
    Entry {
        name: "neg",
        kind: Kind::Map1(|a| -a),
        wgsl: "(-{0})",
    },
    Entry {
        name: "min",
        kind: Kind::Map2(f32::min),
        wgsl: "min({0}, {1})",
    },
    Entry {
        name: "max",
        kind: Kind::Map2(f32::max),
        wgsl: "max({0}, {1})",
    },
    Entry {
        name: "abs",
        kind: Kind::Map1(f32::abs),
        wgsl: "abs({0})",
    },
    Entry {
        name: "sign",
        kind: Kind::Map1(sign),
        wgsl: "sign({0})",
    },
    Entry {
        name: "sin",
        kind: Kind::Map1(f32::sin),
        wgsl: "sin({0})",
    },
    Entry {
        name: "cos",
        kind: Kind::Map1(f32::cos),
        wgsl: "cos({0})",
    },
    Entry {
        name: "tan",
        kind: Kind::Map1(f32::tan),
        wgsl: "tan({0})",
    },
    Entry {
        name: "asin",
        kind: Kind::Map1(f32::asin),
        wgsl: "asin({0})",
    },
    Entry {
        name: "acos",
        kind: Kind::Map1(f32::acos),
        wgsl: "acos({0})",
    },
    Entry {
        name: "atan",
        kind: Kind::Map1(f32::atan),
        wgsl: "atan({0})",
    },
    // `atan2 y x`, as in WGSL.
    Entry {
        name: "atan2",
        kind: Kind::Map2(f32::atan2),
        wgsl: "atan2({0}, {1})",
    },
    Entry {
        name: "sqrt",
        kind: Kind::Map1(f32::sqrt),
        wgsl: "sqrt({0})",
    },
    Entry {
        name: "pow",
        kind: Kind::Map2(f32::powf),
        wgsl: "pow({0}, {1})",
    },
    Entry {
        name: "exp",
        kind: Kind::Map1(f32::exp),
        wgsl: "exp({0})",
    },
    Entry {
        name: "log",
        kind: Kind::Map1(f32::ln),
        wgsl: "log({0})",
    },
    Entry {
        name: "floor",
        kind: Kind::Map1(f32::floor),
        wgsl: "floor({0})",
    },
    Entry {
        name: "fract",
        kind: Kind::Map1(|a| a - a.floor()),
        wgsl: "fract({0})",
    },
    // Floored, as GLSL's `mod`; WGSL's `%` truncates.
    Entry {
        name: "mod",
        kind: Kind::Map2(|a, b| a - b * (a / b).floor()),
        wgsl: "({0} - {1} * floor({0} / {1}))",
    },
    // `count x`: the whole number below `x`, at least 0: a loop count from a frame-stage value.
    Entry {
        name: "count",
        kind: Kind::Map1(|x| x.max(0.0).floor()),
        wgsl: "floor(max({0}, 0.0))",
    },
    // `step edge x`: 1 where x >= edge, else 0, as in WGSL.
    Entry {
        name: "step",
        kind: Kind::Map2(|edge, x| if x >= edge { 1.0 } else { 0.0 }),
        wgsl: "step({0}, {1})",
    },
    Entry {
        name: "clamp",
        kind: Kind::Map3(|x, lo, hi| x.max(lo).min(hi)),
        wgsl: "clamp({0}, {1}, {2})",
    },
    Entry {
        name: "mix",
        kind: Kind::Map3(|a, b, s| a + (b - a) * s),
        wgsl: "mix({0}, {1}, {2})",
    },
    // `smoothstep edge0 edge1 x`, as in WGSL.
    Entry {
        name: "smoothstep",
        kind: Kind::Map3(smoothstep),
        wgsl: "smoothstep({0}, {1}, {2})",
    },
    Entry {
        name: "length",
        kind: Kind::Reduce1(|v| dot(v, v).sqrt()),
        wgsl: "length({0})",
    },
    Entry {
        name: "dot",
        kind: Kind::Reduce2(dot),
        wgsl: "dot({0}, {1})",
    },
    Entry {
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

#[cfg(test)]
mod tests {
    use super::{GROUPS, TABLE};

    #[test]
    fn every_builtin_is_in_one_group() {
        let grouped: Vec<&str> = GROUPS
            .iter()
            .flat_map(|(_, names)| names.iter().copied())
            .collect();
        for entry in TABLE {
            let times = grouped.iter().filter(|name| **name == entry.name).count();
            assert_eq!(times, 1, "{}", entry.name);
        }
        assert_eq!(grouped.len(), TABLE.len());
    }
}
