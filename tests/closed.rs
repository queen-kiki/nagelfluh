//! Functions closed over what they read from outside (`Program::closed`): a function holds the
//! values it read and nothing else of where it was made, so functions written alike that read
//! equal values are one value, and a function prints with what it read.

use nagelfluh::{
    host::Host,
    kernel::{Program, Term, evaluate, named},
    parse::{Supply, core_environment, evaluate_parsed, parse_file, print},
};

/// The value `source` provides.
fn provided(source: &str) -> Term {
    let parsed = parse_file(source, &core_environment(), &Host::new()).expect("parses");
    let ran = evaluate_parsed(&parsed, Supply::Values(&[])).expect("takes no givens");
    ran.value.expect("runs to a value")
}

/// `make x` is a function that read `x`.
const MAKE: &str = "make = (x :: #a@1 | #b@1) => (y :: #c@1) => x, y;\n";

#[test]
fn a_function_holds_nothing_it_does_not_read() {
    let lambda = Program::lambda(Program::Constant(named("a", 1)), Program::Variable(0));
    let alone = evaluate(&lambda, &[]).unwrap();
    let among_others = evaluate(&lambda, &[named("b", 0), named("c", 0)]).unwrap();
    assert_eq!(alone, among_others);
}

#[test]
fn a_function_holds_what_it_reads() {
    let lambda = Program::lambda(Program::Constant(named("a", 1)), Program::Variable(1));
    let reading_b = evaluate(&lambda, &[named("b", 0)]).unwrap();
    let reading_c = evaluate(&lambda, &[named("c", 0)]).unwrap();
    assert_ne!(reading_b, reading_c);
}

#[test]
fn functions_written_alike_are_one_wherever_they_are_defined() {
    let source = "f = (x :: #a@1) => x;\ng = (x :: #a@1) => x;\nprovide f | g";
    assert_eq!(print(&provided(source)), "(x :: #a@1) => x");
}

#[test]
fn a_function_made_twice_from_one_value_is_one() {
    let source = format!("{MAKE}provide make #a | make #a");
    assert_eq!(print(&provided(&source)), "(y :: #c@1) => (#a, y)");
}

#[test]
fn a_captured_parameter_prints_as_its_value() {
    let source = format!("{MAKE}provide make #a | make #b");
    assert_eq!(
        print(&provided(&source)),
        "((y :: #c@1) => (#a, y)) | ((y :: #c@1) => (#b, y))"
    );
}

#[test]
fn a_definition_inside_a_function_prints_as_its_value() {
    let source = "make = (x :: #a@1 | #b@1) => (d = x; (y :: #c@1) => d, y);\nprovide make #a";
    assert_eq!(print(&provided(source)), "(y :: #c@1) => (#a, y)");
}

#[test]
fn a_definition_outside_every_function_prints_as_its_name() {
    let source = "scale = #big;\nf = (x :: #a@1) => x, scale;\nprovide f";
    assert_eq!(print(&provided(source)), "(x :: #a@1) => (x, scale)");
}

#[test]
fn applying_and_lifting_read_what_was_captured() {
    let applied = format!("{MAKE}provide (make #a | make #b) #c");
    assert_eq!(print(&provided(&applied)), "#a, #c | #b, #c");
    let lifted = format!("{MAKE}provide (lift (make #a)) #c@1");
    assert_eq!(print(&provided(&lifted)), "#a@1, #c@1");
}
