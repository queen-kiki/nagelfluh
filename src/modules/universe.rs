//! The universes: `Univ n`, the type of the values on level `n`, which is `Atom@(n+1)*`
//! [10.6], [10.9]. Written with the keyword `Univ`, whose argument is a whole number that may
//! be computed. Knows the core's data and programs; nothing of the surface.

use std::sync::Arc;

use nagelfluh_core::{
    data::{Atom, Data, DataError, Leaf, Level, Token},
    program::{Operation, Operator, Program},
};

/// What `Univ` is called where a program is written out.
pub const UNIV: &str = "Univ";

/// The most levels `Univ` is worked out for one by one; of more, such as `Int`, the result is
/// every piece of data.
const MAX_LEVELS: usize = 64;

/// `Univ n` of the program `level`, which gives the level `n`.
pub fn universe(level: Program) -> Program {
    Program::Operate {
        operator: Operator(Arc::new(Universe)),
        level: 0,
        arguments: vec![level],
    }
}

/// The universe of the level `n`: `Atom@(n+1)*`.
fn of_level(level: Level) -> Result<Data, DataError> {
    Data::atom_on(level + 1)?.many()
}

/// The level a tuple stands for: one whole number on level 0.
fn level(tuple: &[Atom]) -> Option<Level> {
    let [
        Atom::Leaf(Leaf {
            token: Token::Number(bits),
            level: 0,
        }),
    ] = tuple
    else {
        return None;
    };
    let number = f64::from_bits(*bits);
    (number.fract() == 0.0 && number.abs() <= Level::MAX as f64).then_some(number as Level)
}

/// A level to its universe. Of few levels, the universe of each; of more, any data.
#[derive(Debug)]
struct Universe;

impl Operation for Universe {
    fn name(&self) -> &str {
        UNIV
    }

    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError> {
        let Some(tuples) = arguments[0].tuples(MAX_LEVELS)? else {
            return Data::anything();
        };
        let mut levels = tuples.iter().filter_map(|tuple| level(tuple));
        levels.try_fold(Data::nothing(), |all, level| Ok(all.sum(&of_level(level)?)))
    }

    fn takes_all(&self, arguments: &[Data]) -> Result<bool, DataError> {
        let Some(tuples) = arguments[0].tuples(MAX_LEVELS)? else {
            return Ok(false);
        };
        Ok(tuples.iter().all(|tuple| level(tuple).is_some()))
    }
}
