//! An operation of a host for the tests: a number times a factor, as a member of a native
//! module. Knows nothing of what a test checks about it.

use std::sync::Arc;

use nagelfluh::native::Member;
use nagelfluh_core::{
    data::{Atom, Data, DataError, Kind, Leaf, Token},
    program::{Operation, Operator, Program, Written},
    run::run,
};

/// The most numbers multiplied one by one; of more, the result is any number.
const MAX_NUMBERS: usize = 16;

/// Multiplies a number by its factor.
#[derive(Debug)]
pub struct Times {
    pub name: &'static str,
    pub factor: f64,
}

impl Operation for Times {
    fn name(&self) -> &str {
        self.name
    }

    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError> {
        let number = |tuple: &Vec<Atom>| match tuple.as_slice() {
            [
                Atom::Leaf(Leaf {
                    token: Token::Number(bits),
                    level: 0,
                }),
            ] => Some(f64::from_bits(*bits)),
            _ => None,
        };
        let Some(tuples) = arguments[0].tuples(MAX_NUMBERS)? else {
            return Ok(numbers());
        };
        let products = tuples.iter().filter_map(number).map(|x| self.factor * x);
        Ok(products.fold(Data::nothing(), |all, product| {
            all.sum(&Data::leaf(&Leaf::new(Token::number(product), 0)))
        }))
    }
}

/// Every number on level 0.
fn numbers() -> Data {
    Data::kinds(&[Kind::Whole, Kind::Fraction], 0)
}

/// The member `name` of a native module: the function multiplying a number by `factor`.
pub fn times(name: &'static str, factor: f64) -> (String, Member) {
    let function = Program::Lambda {
        parameter: Written("x".into()),
        domain: Arc::new(Program::Constant(numbers())),
        body: Arc::new(Program::Operate {
            operator: Operator(Arc::new(Times { name, factor })),
            level: 0,
            arguments: vec![Program::Variable(0)],
        }),
    };
    let made = run(&function, &[]).expect("a function of constants runs");
    (name.to_owned(), Member::Value(made.value))
}
