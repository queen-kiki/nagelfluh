//! `within`, `&` and `|` on types, recursive types and runs among them, against membership:
//! what `holds` says of single tuples. `within` is exact [18.3], so a finite set of tuples is
//! within a type exactly when the type holds each of them, and `a within b` says the same as
//! `a within a & b` [4.8].

mod support;

use std::collections::BTreeSet;

use nagelfluh_core::data::{Data, DataError, Tuple};
use proptest::prelude::*;
use support::{label, name, of_model, tuples};

/// A type, written without naming its recursive types.
#[derive(Clone, Debug)]
enum Shape {
    Name(usize),
    Unit,
    Any,
    /// The nearest recursive type around; nothing outside every one.
    Itself,
    Sum(Box<Shape>, Box<Shape>),
    Tuple(Box<Shape>, Box<Shape>),
    Boxed(Option<usize>, Box<Shape>),
    Many(Box<Shape>),
    Recursive(Box<Shape>),
}

const NAMES: [&str; 3] = ["a", "b", "c"];
const LABELS: [&str; 2] = ["l", "m"];

fn shape() -> impl Strategy<Value = Shape> {
    let leaf = prop_oneof![
        (0..3usize).prop_map(Shape::Name),
        Just(Shape::Unit),
        Just(Shape::Any),
        Just(Shape::Itself),
    ];
    leaf.prop_recursive(4, 16, 2, |inner| {
        let boxed = || inner.clone().prop_map(Box::new);
        prop_oneof![
            (boxed(), boxed()).prop_map(|(first, second)| Shape::Sum(first, second)),
            (boxed(), boxed()).prop_map(|(first, second)| Shape::Tuple(first, second)),
            (prop::option::of(0..2usize), boxed())
                .prop_map(|(label, content)| Shape::Boxed(label, content)),
            boxed().prop_map(Shape::Many),
            boxed().prop_map(Shape::Recursive),
        ]
    })
}

/// The data of a shape, `itself` being the nearest recursive type around.
fn data(shape: &Shape, itself: &Data) -> Result<Data, DataError> {
    Ok(match shape {
        Shape::Name(which) => name(NAMES[*which]),
        Shape::Unit => Data::unit(),
        Shape::Any => Data::anything()?,
        Shape::Itself => itself.clone(),
        Shape::Sum(first, second) => data(first, itself)?.sum(&data(second, itself)?),
        Shape::Tuple(first, second) => data(first, itself)?.tuple(&data(second, itself)?)?,
        Shape::Boxed(which, content) => {
            data(content, itself)?.boxed(which.and_then(|which| label(LABELS[which])))
        }
        // A run of what is not single atoms is no type: the shape then stands for what it
        // would be a run of.
        Shape::Many(of) => {
            let of = data(of, itself)?;
            of.many().unwrap_or(of)
        }
        // Neither is a recursive type that names itself outside a box: the shape then stands
        // for its description with nothing for the type.
        Shape::Recursive(description) => {
            let (variable, inside) = Data::variable();
            match Data::recursive(variable, &data(description, &inside)?) {
                Ok(recursive) => recursive,
                Err(_) => data(description, &Data::nothing())?,
            }
        }
    })
}

/// The type of a shape; `None` where it is too large to build.
fn type_of(shape: &Shape) -> Option<Data> {
    data(shape, &Data::nothing()).ok()
}

/// What the laws say of two types and some tuples; an error where the kernel stops.
fn laws(narrow: &Data, wide: &Data, sample: &BTreeSet<Tuple>) -> Result<(), DataError> {
    // One type within another: every tuple of the first is in the second.
    let within = narrow.within(wide)?;
    if within {
        for tuple in sample {
            assert!(!narrow.holds(tuple)? || wide.holds(tuple)?);
        }
    }
    // A finite set of tuples is within a type exactly when the type holds each.
    let mut held = BTreeSet::new();
    for tuple in sample {
        if wide.holds(tuple)? {
            held.insert(tuple.clone());
        }
    }
    assert!(of_model(&held).within(wide)?);
    for tuple in sample.difference(&held) {
        let mut with_one_more = held.clone();
        with_one_more.insert(tuple.clone());
        assert!(!of_model(&with_one_more).within(wide)?);
    }
    // `&` and `|` hold what both, and what either, holds.
    let shared = narrow.meet(wide)?;
    let either = narrow.sum(wide);
    for tuple in sample {
        let (first, second) = (narrow.holds(tuple)?, wide.holds(tuple)?);
        assert_eq!(shared.holds(tuple)?, first && second);
        assert_eq!(either.holds(tuple)?, first || second);
    }
    // `a within b` says the same as `a within a & b` [4.8].
    assert!(shared.within(narrow)?);
    assert!(shared.within(wide)?);
    assert_eq!(narrow.within(&shared)?, within);
    assert!(narrow.within(&either)?);
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(3000))]

    #[test]
    fn within_is_what_membership_says(narrow in shape(), wide in shape(), sample in tuples()) {
        let (Some(narrow), Some(wide)) = (type_of(&narrow), type_of(&wide)) else {
            return Err(TestCaseError::reject("too large"));
        };
        match laws(&narrow, &wide, &sample) {
            Ok(()) => {}
            // A run inside a recursive type is found not to be one of single atoms only
            // when it is looked at: such a shape is no type.
            Err(DataError::ManyOfTuples) => return Err(TestCaseError::reject("not a type")),
            Err(other) => prop_assert!(false, "{other}"),
        }
    }
}

/// Two recursive types that are not written alike are compared through what they share,
/// which is written one way whatever the order they met in; the comparison then ends.
#[test]
fn comparing_recursive_types_written_apart_ends() {
    let (variable, itself) = Data::variable();
    let any = Data::anything().unwrap();
    let never = Data::recursive(variable, &any.tuple(&itself.boxed(None)).unwrap()).unwrap();
    let any_again = Data::anything().unwrap();
    assert!(!any_again.within(&never).unwrap());
    assert!(never.within(&any_again).unwrap());
    assert!(any_again.within(&any).unwrap());
}
