//! The entries of the arithmetic: the operators on `Num`, each with its name, how it computes,
//! and whether it keeps `Int`.

use super::arithmetic::{Entry, Shape};

/// An entry whose result is a `Num`.
const fn float(name: &'static str, shape: Shape) -> Entry {
    Entry {
        name,
        shape,
        preserves_int: false,
        returns_int: false,
    }
}

/// An entry whose result is an `Int` where its arguments are.
const fn int_preserving(name: &'static str, shape: Shape) -> Entry {
    Entry {
        name,
        shape,
        preserves_int: true,
        returns_int: false,
    }
}

/// The operators on `Num`. No program reads them until the language has its operators again.
pub static OPERATORS: &[Entry] = &[
    int_preserving("add", Shape::Map2(|a, b| a + b)),
    int_preserving("sub", Shape::Map2(|a, b| a - b)),
    int_preserving("mul", Shape::Map2(|a, b| a * b)),
    float("div", Shape::Map2(|a, b| a / b)),
    int_preserving("neg", Shape::Map1(|a| -a)),
];
