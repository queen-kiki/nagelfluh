//! Keys: `key` is the pair `seal` and `open` of the scope it is written in. What a key seals
//! only its `open` reads; the same function gives the same key on every call, another scope
//! another key; sealing a type gives the type of the sealed values; a module's sealed values
//! are opened through what it provides; a native module has a key of its own; a sealed box is
//! no field of a record; the type of a given is outside the program's body.

use nagelfluh::{
    host::Host,
    native::{Member, NativeModule, key},
    parse::{
        Severity, Supply, SyntaxError, core_environment, evaluate_parsed, parse_file, print,
        record::labels, severity,
    },
};
use nagelfluh_core::findings::FindingKind;

/// `source` run with no inputs, printed, and the kinds of its error findings.
fn run(host: &Host, source: &str) -> (String, Vec<FindingKind>) {
    let parsed = parse_file(source, &core_environment(), host).unwrap();
    let ran = evaluate_parsed(&parsed, Supply::Values(&[])).unwrap();
    (print(&ran.value), errors(&ran.findings))
}

/// The kinds of the error findings of checking `source`.
fn check(host: &Host, source: &str) -> Vec<FindingKind> {
    let parsed = parse_file(source, &core_environment(), host).unwrap();
    let checked = evaluate_parsed(&parsed, Supply::Types).unwrap();
    errors(&checked.findings)
}

fn errors(findings: &[nagelfluh_core::findings::Finding]) -> Vec<FindingKind> {
    let is_error = |kind: &FindingKind| severity(*kind) == Severity::Error;
    findings.iter().map(|f| f.kind).filter(is_error).collect()
}

fn value(host: &Host, source: &str) -> String {
    let (value, errors) = run(host, source);
    assert!(errors.is_empty(), "{errors:?}");
    value
}

/// A module that makes vectors under its own key and gives their type and `open`.
const VECTORS: &str = "
k = key;
Vec = (n :: Int) => k.seal (length: lift n);
zeros = (n :: Int) => k.seal (length: n);
provide (Vec: Vec, zeros: zeros, open: k.open, secret: k.seal 42)
";

#[test]
fn what_a_key_seals_its_open_reads() {
    let host = Host::new();
    assert_eq!(
        value(&host, "k = key;\nprovide k.open (k.seal (a: 1))"),
        "a: 1"
    );
}

#[test]
fn a_label_does_not_read_a_sealed_box() {
    let host = Host::new();
    let (_, errors) = run(&host, "k = key;\nprovide (k.seal (a: 1)).a");
    assert_eq!(errors, [FindingKind::NoSuchBox]);
}

#[test]
fn a_key_does_not_open_a_written_label() {
    let host = Host::new();
    let (_, errors) = run(&host, "k = key;\nprovide k.open (seal: 1)");
    assert_eq!(errors, [FindingKind::NoSuchBox]);
}

#[test]
fn a_function_gives_the_same_key_on_every_call() {
    let host = Host::new();
    let source = "f = (x :: Num) => key;\nprovide (f 1).open ((f 2).seal 7)";
    assert_eq!(value(&host, source), "7");
}

#[test]
fn another_scope_has_another_key() {
    let host = Host::new();
    let source = "k = key;\ninner = (x :: Num) => key;\nprovide (inner 1).open (k.seal 7)";
    let (_, errors) = run(&host, source);
    assert_eq!(errors, [FindingKind::NoSuchBox]);
}

#[test]
fn a_sealed_type_is_the_type_of_the_sealed_values() {
    let host = Host::new().with_source("vectors", VECTORS);
    let fits = "use vectors;\nprovide (vectors.zeros 3) :: vectors.Vec 3";
    assert!(check(&host, fits).is_empty());
    let longer = "use vectors;\nprovide (vectors.zeros 3) :: vectors.Vec 4";
    assert_eq!(check(&host, longer), [FindingKind::DoesNotFit]);
}

#[test]
fn a_module_s_sealed_values_are_opened_through_what_it_provides() {
    let host = Host::new().with_source("vectors", VECTORS);
    let read = "use vectors;\nprovide (vectors.open (vectors.zeros 3)).length";
    assert_eq!(value(&host, read), "3");
    let own_key = "use vectors;\nprovide key.open (vectors.zeros 3)";
    assert_eq!(run(&host, own_key).1, [FindingKind::NoSuchBox]);
}

#[test]
fn a_value_sealed_elsewhere_does_not_have_a_module_s_type() {
    let host = Host::new().with_source("vectors", VECTORS);
    let forged = "use vectors;\nprovide key.seal (length: 3) :: vectors.Vec 3";
    assert_eq!(check(&host, forged), [FindingKind::DoesNotFit]);
}

#[test]
fn a_native_module_seals_with_a_key_of_its_own() {
    let made = key("data");
    let host = Host::new().with_native(NativeModule {
        name: "data".into(),
        members: vec![
            ("key".into(), Member::Value(made)),
            ("one".into(), Member::Definition("key.seal 1".into())),
            ("open".into(), Member::Definition("key.open".into())),
        ],
    });
    assert_eq!(value(&host, "use data;\nprovide data.open data.one"), "1");
    let own_key = "use data;\nprovide key.open data.one";
    assert_eq!(run(&host, own_key).1, [FindingKind::NoSuchBox]);
}

#[test]
fn a_sealed_box_is_no_field_of_a_record() {
    let host = Host::new().with_source("vectors", VECTORS);
    let members = host.members("vectors").unwrap();
    assert_eq!(members, ["Vec", "zeros", "open", "secret"]);
    let parsed = parse_file(
        "k = key;\nprovide (a: 1, k.seal 2)",
        &core_environment(),
        &host,
    );
    let ran = evaluate_parsed(&parsed.unwrap(), Supply::Values(&[])).unwrap();
    assert_eq!(labels(&ran.value), ["a"]);
}

#[test]
fn the_type_of_a_given_is_outside_the_program_s_body() {
    let host = Host::new();
    let own = "x = given (key.seal Num);\nprovide x";
    let parsed = parse_file(own, &core_environment(), &host).unwrap();
    assert!(errors(&evaluate_parsed(&parsed, Supply::Types).unwrap().findings).is_empty());
    let bodys_key = "x = given (key.seal Num);\nprovide key.open x";
    assert_eq!(check(&host, bodys_key), [FindingKind::NoSuchBox]);
    let definition = "k = key;\nx = given (k.seal Num);\nprovide k.open x";
    let errors = parse_file(definition, &core_environment(), &host).unwrap_err();
    assert!(
        matches!(errors.as_slice(), [SyntaxError::Unbound { name, .. }] if name == "k"),
        "{errors:?}"
    );
}
