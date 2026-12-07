//! What a host sees of the core beside values: data as text, an operation it adds, and
//! programs deep enough to need more stack.

mod support;

use std::sync::Arc;

use nagelfluh_core::{
    data::{Atom, Data, DataError, Leaf, Names, Token},
    findings::FindingKind,
    program::{Operation, Operator, Place, Program, Written},
    run::{check, run},
    value::Value,
};
use support::{label, leaves_on, name, name_on, programs::*, sum_of, tuple_of};

#[test]
fn data_prints_as_it_is_written() {
    let recipe = tuple_of(&[sum_of(&[name("banana"), name("apple")]), name("chocolate")]);
    assert_eq!(recipe.to_string(), "(#apple | #banana), #chocolate");
    assert_eq!(
        recipe.boxed(label("smoothie")).to_string(),
        "smoothie: ((#apple | #banana), #chocolate)"
    );
    assert_eq!(name("a").boxed(None).to_string(), "{#a}");
    assert_eq!(Data::nothing().to_string(), "!");
    assert_eq!(Data::unit().to_string(), "()");
    assert_eq!(
        sum_of(&[tuple_of(&[name("a"), name("b")]), name("c")]).to_string(),
        "(#a, #b) | #c"
    );
}

#[test]
fn named_pieces_print_by_their_names() {
    let fruit = sum_of(&[
        name_on("banana", 1),
        name_on("apple", 1),
        name_on("berry", 1),
    ]);
    let blendable = sum_of(&[fruit.clone(), name_on("chocolate", 1)]);
    let names = Names::new([
        ("Fruit".to_owned(), fruit.clone()),
        ("Blendable".to_owned(), blendable.clone()),
        ("rock".to_owned(), name_on("stone", 1)),
    ]);
    assert_eq!(blendable.many().unwrap().written_with(&names), "Blendable*");
    let more = sum_of(&[blendable.clone(), name_on("stone", 1)]);
    assert_eq!(more.written_with(&names), "Blendable | rock");
    let without_rock = names.except(&name_on("stone", 1));
    assert_eq!(more.written_with(&without_rock), "Blendable | #stone@1");
    let pair = tuple_of(&[fruit, leaves_on(2)]);
    assert_eq!(pair.written_with(&names), "Fruit, Leaf@2");
    assert_eq!(
        blendable.written_with(&Names::default()),
        blendable.to_string()
    );
}

#[test]
fn types_print_by_their_names() {
    assert_eq!(leaves_on(1).to_string(), "Leaf@1");
    assert_eq!(leaves_on(2).to_string(), "Leaf@2");
    assert_eq!(leaves_on(1).sum(&name("a")).to_string(), "Leaf@1 | #a");
    assert_eq!(leaves_on(1).many().unwrap().to_string(), "Leaf@1*");
    assert_eq!(name_on("chocolate", 1).to_string(), "#chocolate@1");
    assert_eq!(Data::atom_on(1).unwrap().to_string(), "Atom@1");
    assert_eq!(
        Data::atom_on(2).unwrap().many().unwrap().to_string(),
        "Univ@1"
    );
}

/// `join` on names: the name of both, one after the other; of anything else, some name.
#[derive(Debug)]
struct Join;

impl Operation for Join {
    fn name(&self) -> &str {
        "join"
    }

    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError> {
        let names = |data: &Data| -> Result<Option<Vec<String>>, DataError> {
            let Some(tuples) = data.tuples(16)? else {
                return Ok(None);
            };
            let name = |tuple: &Vec<Atom>| match tuple.as_slice() {
                [
                    Atom::Leaf(Leaf {
                        token: Token::Name(name),
                        level: 0,
                    }),
                ] => Some(name.to_string()),
                _ => None,
            };
            Ok(tuples.iter().map(name).collect())
        };
        let [first, second] = arguments else {
            return Ok(Data::nothing());
        };
        let (Some(first), Some(second)) = (names(first)?, names(second)?) else {
            return Ok(leaves_on(0));
        };
        let joined = first
            .iter()
            .flat_map(|a| second.iter().map(move |b| name(&format!("{a}{b}"))));
        Ok(sum_of(&joined.collect::<Vec<_>>()))
    }
}

fn join(first: Program, second: Program) -> Program {
    Program::Operate {
        operator: Operator(Arc::new(Join)),
        level: 0,
        arguments: vec![first, second],
    }
}

#[test]
fn a_host_adds_an_operation_on_data() {
    let ran = run(&join(constant(name("ba")), constant(name("na"))), &[]).unwrap();
    assert_eq!(ran.findings, []);
    assert!(ran.value.data_part().same(&name("bana")).unwrap());
}

#[test]
fn an_operation_is_checked_one_level_up() {
    let program = join(var(0), constant(name("na")));
    let checked = check(&program, &[of_type(leaves_on(1))]).unwrap();
    assert_eq!(checked.findings, []);
    assert!(checked.value.data_part().same(&leaves_on(1)).unwrap());
}

#[test]
fn an_operation_given_a_function_drops_it() {
    let ran = run(
        &join(lambda(constant(name("a")), var(0)), constant(name("na"))),
        &[],
    )
    .unwrap();
    assert_eq!(
        ran.findings
            .iter()
            .map(|finding| finding.kind)
            .collect::<Vec<_>>(),
        [FindingKind::NotData]
    );
}

#[test]
fn a_finding_names_the_place_around_it() {
    let call = apply(lambda(constant(name("a")), var(0)), constant(name("b")));
    let ran = run(&Program::At(Written(Place(7)), Arc::new(call)), &[]).unwrap();
    assert_eq!(ran.findings[0].place, Some(Place(7)));
}

/// How many definitions deep the long program is.
const DEPTH: usize = 100_000;

#[test]
fn a_long_chain_of_definitions_runs_and_drops_without_overflowing_the_stack() {
    let mut program = var(0);
    for _ in 0..DEPTH {
        program = define(var(0), program);
    }
    let ran = run(&program, &[Value::known(name("a"))]).unwrap();
    assert!(ran.value.data_part().same(&name("a")).unwrap());
}
