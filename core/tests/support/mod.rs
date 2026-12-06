//! What the tests share: short ways to write data, and the set model the laws are checked
//! against: a piece of data is the set of its tuples.

#![allow(dead_code)] // each test target uses a part of this

use std::collections::BTreeSet;

use nagelfluh_core::data::{Atom, Data, Kind, Leaf, Level, Token, Tuple};
use proptest::prelude::*;

/// The most tuples the model lists.
pub const MODEL_LIMIT: usize = 4096;

pub fn name(name: &str) -> Data {
    name_on(name, 0)
}

pub fn name_on(name: &str, level: Level) -> Data {
    Data::leaf(&Leaf::new(Token::name(name), level))
}

pub fn number(value: f64) -> Data {
    Data::leaf(&Leaf::new(Token::number(value), 0))
}

/// `Num` for the numbers on level `level - 1`.
pub fn num(level: Level) -> Data {
    Data::kinds(&[Kind::Whole, Kind::Fraction], level)
}

pub fn label(label: &str) -> Option<std::sync::Arc<str>> {
    Some(label.into())
}

pub fn sum_of(parts: &[Data]) -> Data {
    parts
        .iter()
        .fold(Data::nothing(), |sum, part| sum.sum(part))
}

pub fn tuple_of(parts: &[Data]) -> Data {
    parts
        .iter()
        .fold(Data::unit(), |tuple, part| tuple.tuple(part).unwrap())
}

/// The set of tuples a finite piece of data is.
pub fn model(data: &Data) -> BTreeSet<Tuple> {
    data.tuples(MODEL_LIMIT)
        .unwrap()
        .expect("finite data")
        .into_iter()
        .collect()
}

/// The data of a set of tuples.
pub fn of_model(tuples: &BTreeSet<Tuple>) -> Data {
    tuples.iter().fold(Data::nothing(), |data, tuple| {
        data.sum(&Data::of_tuple(tuple))
    })
}

fn atom() -> impl Strategy<Value = Atom> {
    let leaf = (prop::sample::select(vec!["a", "b", "c"]), 0..2i64)
        .prop_map(|(name, level)| Atom::Leaf(Leaf::new(Token::name(name), level)));
    leaf.prop_recursive(2, 6, 2, |inner| {
        let labels = prop::option::of(prop::sample::select(vec!["l", "m"]));
        (labels, prop::collection::vec(inner, 0..3))
            .prop_map(|(label, content)| Atom::Box(label.map(Into::into), content.into()))
    })
}

/// A small finite set of small tuples.
pub fn tuples() -> impl Strategy<Value = BTreeSet<Tuple>> {
    prop::collection::btree_set(prop::collection::vec(atom(), 0..3), 0..4)
}

/// Short ways to write programs.
pub mod programs {
    use std::sync::Arc;

    use nagelfluh_core::{
        data::Data,
        program::{Program, Written},
        run::Given,
        value::Value,
    };

    /// A given known only as some data within `type_of`.
    pub fn of_type(type_of: Data) -> Given {
        Given::Type(Value::known(type_of))
    }

    pub fn constant(data: Data) -> Program {
        Program::Constant(data)
    }

    pub fn var(index: usize) -> Program {
        Program::Variable(index)
    }

    pub fn lambda(domain: Program, body: Program) -> Program {
        Program::Lambda {
            parameter: Written::default(),
            domain: Arc::new(domain),
            body: Arc::new(body),
        }
    }

    pub fn apply(function: Program, argument: Program) -> Program {
        Program::Apply {
            function: Arc::new(function),
            argument: Arc::new(argument),
        }
    }

    pub fn sum(first: Program, second: Program) -> Program {
        Program::Sum(Arc::new(first), Arc::new(second))
    }

    pub fn tuple(first: Program, second: Program) -> Program {
        Program::Tuple(Arc::new(first), Arc::new(second))
    }

    pub fn fit(value: Program, to: Program) -> Program {
        Program::Fit {
            value: Arc::new(value),
            to: Arc::new(to),
        }
    }

    pub fn arrow(from: Program, to: Program) -> Program {
        Program::Arrow {
            from: Arc::new(from),
            to: Arc::new(to),
        }
    }

    pub fn boxed(label: Option<&str>, content: Program) -> Program {
        Program::Boxed {
            label: label.map(Into::into),
            content: Arc::new(content),
        }
    }

    pub fn get(label: &str, of: Program) -> Program {
        Program::Get {
            label: label.into(),
            of: Arc::new(of),
        }
    }

    pub fn unbox(label: Option<&str>, of: Program) -> Program {
        Program::Unbox {
            label: label.map(Into::into),
            of: Arc::new(of),
        }
    }

    pub fn many(of: Program) -> Program {
        Program::Many(Arc::new(of))
    }

    pub fn moved(by: i64, of: Program) -> Program {
        Program::Moved {
            by,
            of: Arc::new(of),
        }
    }

    pub fn define(value: Program, body: Program) -> Program {
        Program::Define {
            name: Written::default(),
            value: Arc::new(value),
            body: Arc::new(body),
        }
    }

    pub fn fold(function: Program, of: Program) -> Program {
        Program::Fold {
            function: Arc::new(function),
            of: Arc::new(of),
        }
    }

    pub fn recursive(description: Program) -> Program {
        Program::Recursive {
            name: Written::default(),
            description: Arc::new(description),
        }
    }
}
