//! What a host sees of the core beside values: data as text, an operation it adds, and
//! programs deep enough to need more stack.

mod support;

use std::sync::Arc;

use nagelfluh_core::{
    data::{Data, DataError, Kind, Leaf, Names, Token},
    findings::FindingKind,
    program::{Operation, Operator, Place, Program, Written},
    run::{check, run},
    value::Value,
};
use support::{label, name, name_on, num, number, programs::*, sum_of, tuple_of};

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
    let pair = tuple_of(&[fruit, num(1)]);
    assert_eq!(pair.written_with(&names), "Fruit, Num");
    assert_eq!(
        blendable.written_with(&Names::default()),
        blendable.to_string()
    );
}

#[test]
fn types_print_by_their_names() {
    assert_eq!(num(1).to_string(), "Num");
    assert_eq!(num(2).to_string(), "Num@2");
    assert_eq!(Data::kinds(&[Kind::Whole], 1).to_string(), "Int");
    assert_eq!(num(1).many().unwrap().to_string(), "Num*");
    assert_eq!(name_on("chocolate", 1).to_string(), "#chocolate@1");
    assert_eq!(number(1.5).to_string(), "1.5");
    assert_eq!(
        Data::leaf(&Leaf::new(Token::text("hi"), 0)).to_string(),
        "\"hi\""
    );
}

/// `+` on numbers: the sum of two numbers; of anything else, some number.
#[derive(Debug)]
struct Add;

impl Operation for Add {
    fn name(&self) -> &str {
        "add"
    }

    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError> {
        let numbers = |data: &Data| -> Result<Option<Vec<f64>>, DataError> {
            let Some(tuples) = data.tuples(16)? else {
                return Ok(None);
            };
            let number = |tuple: &Vec<nagelfluh_core::data::Atom>| match tuple.as_slice() {
                [
                    nagelfluh_core::data::Atom::Leaf(Leaf {
                        token: Token::Number(bits),
                        level: 0,
                    }),
                ] => Some(f64::from_bits(*bits)),
                _ => None,
            };
            Ok(tuples.iter().map(number).collect())
        };
        let [first, second] = arguments else {
            return Ok(Data::nothing());
        };
        let (Some(first), Some(second)) = (numbers(first)?, numbers(second)?) else {
            return Ok(num(0));
        };
        let sums = first
            .iter()
            .flat_map(|a| second.iter().map(move |b| number(a + b)));
        Ok(sum_of(&sums.collect::<Vec<_>>()))
    }
}

fn add(first: Program, second: Program) -> Program {
    Program::Operate {
        operator: Operator(Arc::new(Add)),
        level: 0,
        arguments: vec![first, second],
    }
}

#[test]
fn a_host_adds_an_operation_on_data() {
    let ran = run(&add(constant(number(1.0)), constant(number(2.0))), &[]).unwrap();
    assert_eq!(ran.findings, []);
    assert!(ran.value.data_part().same(&number(3.0)).unwrap());
}

#[test]
fn an_operation_is_checked_one_level_up() {
    let program = add(var(0), constant(number(2.0)));
    let checked = check(&program, &[of_type(num(1))]).unwrap();
    assert_eq!(checked.findings, []);
    assert!(checked.value.data_part().same(&num(1)).unwrap());
}

#[test]
fn an_operation_given_a_function_drops_it() {
    let ran = run(
        &add(lambda(constant(name("a")), var(0)), constant(number(2.0))),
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
