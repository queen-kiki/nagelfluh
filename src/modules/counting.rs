//! Counting with `fold` [19]: `nat n` is the number `n` as a chain of boxes, `z: ()` under `n`
//! boxes labelled `s`, which a `fold` walks once per `s`; `NatTree` is the type of every such
//! chain. Knows the core's data and programs; nothing of the surface.

use std::sync::{Arc, LazyLock};

use nagelfluh_core::{
    data::{Atom, Data, DataError, Kind, Leaf, Token},
    program::{Operation, Operator, Program, Written},
    run::run,
    value::Value,
};

/// The name of the function from a number to its chain.
pub const NAT: &str = "nat";
/// The name of the type of every chain.
pub const NAT_TREE: &str = "NatTree";

/// The longest chain `nat` builds. A larger number is known only as some chain.
pub const MAX_CHAIN: usize = 1024;

/// The labels of a chain's boxes [19.1].
const ZERO: &str = "z";
const NEXT: &str = "s";

/// The most numbers `nat` turns into chains one by one; of more, the result is any chain.
const MAX_NUMBERS: usize = 64;

/// `μ T. z: () | s: T`: every chain. Labels have no level, so it is its own lift.
pub fn nat_tree() -> Data {
    NAT_TREE_DATA.clone()
}

static NAT_TREE_DATA: LazyLock<Data> = LazyLock::new(|| {
    let (variable, itself) = Data::variable();
    let zero = Data::unit().boxed(Some(ZERO.into()));
    let description = zero.sum(&itself.boxed(Some(NEXT.into())));
    Data::recursive(variable, &description).expect("a chain names itself inside a box")
});

/// The chain of `count`.
fn chain(count: usize) -> Data {
    let zero = Data::unit().boxed(Some(ZERO.into()));
    (0..count).fold(zero, |chain, _| chain.boxed(Some(NEXT.into())))
}

/// How long the chain of a tuple is: one whole number on level 0, from 0 to `MAX_CHAIN`.
fn count(tuple: &[Atom]) -> Option<usize> {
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
    let whole = number >= 0.0 && number.fract() == 0.0 && number <= MAX_CHAIN as f64;
    whole.then_some(number as usize)
}

/// A number to its chain. Of few numbers, the chain of each; of more, such as `Int`, every
/// chain.
#[derive(Debug)]
struct Nat;

impl Operation for Nat {
    fn name(&self) -> &str {
        NAT
    }

    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError> {
        let Some(tuples) = arguments[0].tuples(MAX_NUMBERS)? else {
            return Ok(nat_tree());
        };
        let chains = tuples.iter().filter_map(|tuple| count(tuple));
        Ok(chains.fold(Data::nothing(), |all, count| all.sum(&chain(count))))
    }
}

/// The function `nat`, made once.
pub fn nat() -> Value {
    NAT_FUNCTION.clone()
}

static NAT_FUNCTION: LazyLock<Value> = LazyLock::new(|| {
    let function = Program::Lambda {
        parameter: Written("n".into()),
        domain: Arc::new(Program::Constant(Data::kinds(&[Kind::Whole], 0))),
        body: Arc::new(Program::Operate {
            operator: Operator(Arc::new(Nat)),
            level: 0,
            arguments: vec![Program::Variable(0)],
        }),
    };
    let made = run(&function, &[]).expect("a function of constants runs");
    made.value
});
