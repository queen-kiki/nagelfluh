//! Keys: `key` is the pair `seal` and `open` of the scope it is written in. What a key seals
//! only its `open` reads; the same function gives the same key on every call, another scope
//! another key; sealing a type gives the type of the sealed values; a module's sealed values
//! are opened through its entries; a native module has a key of its own; a sealed box is no
//! field of a record; the type of a given is outside the function the given makes.

use nagelfluh::{
    host::Host,
    native::{Member, NativeModule, key},
    parse::{
        Severity, Supply, core_environment, evaluate_parsed, main_of, parse_file, print,
        record::labels, severity,
    },
};
use nagelfluh_core::{findings::FindingKind, value::Value};

/// `source` run with no inputs, its `main` printed, and the kinds of its error findings.
fn run(host: &Host, source: &str) -> (String, Vec<FindingKind>) {
    let (main, errors) = ran(host, source);
    (print(&main), errors)
}

/// `source` run with no inputs: its `main`, and the kinds of its error findings.
fn ran(host: &Host, source: &str) -> (Value, Vec<FindingKind>) {
    let parsed = parse_file(source, &core_environment(), host).unwrap();
    let ran = evaluate_parsed(&parsed, Supply::Values(&[])).unwrap();
    let main = main_of(&ran.value).unwrap_or(ran.value);
    (main, errors(&ran.findings))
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
private def k :: (seal: Any -> key.seal Any, open: key.seal Any -> Any) = key;
def Vec :: Int -> Univ 1 = (n :: Int) => k.seal (length: lift n);
def zeros :: Int -> k.seal (length: Int) = (n :: Int) => k.seal (length: n);
def open :: k.seal Any -> Any = k.open;
def secret :: k.seal Num = k.seal 42;
";

#[test]
fn what_a_key_seals_its_open_reads() {
    let host = Host::new();
    assert_eq!(
        value(
            &host,
            "def main :: Any = let k = key; k.open (k.seal (a: 1));"
        ),
        "a: 1"
    );
}

#[test]
fn a_label_does_not_read_a_sealed_box() {
    let host = Host::new();
    let (_, errors) = run(&host, "def main :: Any = let k = key; (k.seal (a: 1)).a;");
    assert_eq!(errors, [FindingKind::NoSuchBox, FindingKind::Nothing]);
}

#[test]
fn a_key_does_not_open_a_written_label() {
    let host = Host::new();
    let (_, errors) = run(&host, "def main :: Any = let k = key; k.open (seal: 1);");
    assert_eq!(errors, [FindingKind::NoSuchBox, FindingKind::Nothing]);
}

#[test]
fn a_function_gives_the_same_key_on_every_call() {
    let host = Host::new();
    let source = "def main :: Any = let f = (x :: Num) => key; (f 1).open ((f 2).seal 7);";
    assert_eq!(value(&host, source), "7");
}

#[test]
fn another_scope_has_another_key() {
    let host = Host::new();
    let source = "def main :: Any = let k = key; let inner = (x :: Num) => key;\n\
        (inner 1).open (k.seal 7);";
    let (_, errors) = run(&host, source);
    assert_eq!(errors, [FindingKind::NoSuchBox, FindingKind::Nothing]);
}

#[test]
fn a_sealed_type_is_the_type_of_the_sealed_values() {
    let host = Host::new().with_source("vectors", VECTORS);
    let fits = "mod vectors;\ndef main :: vectors.Vec 3 = vectors.zeros 3;";
    assert!(check(&host, fits).is_empty());
    let longer = "mod vectors;\ndef main :: vectors.Vec 4 = vectors.zeros 3;";
    assert_eq!(
        check(&host, longer),
        [FindingKind::DoesNotFit, FindingKind::Nothing]
    );
}

#[test]
fn a_module_s_sealed_values_are_opened_through_its_entries() {
    let host = Host::new().with_source("vectors", VECTORS);
    let read = "mod vectors;\ndef main :: Any = (vectors.open (vectors.zeros 3)).length;";
    assert_eq!(value(&host, read), "3");
    let own_key = "mod vectors;\ndef main :: Any = key.open (vectors.zeros 3);";
    assert_eq!(
        run(&host, own_key).1,
        [FindingKind::NoSuchBox, FindingKind::Nothing]
    );
}

#[test]
fn a_value_sealed_elsewhere_does_not_have_a_module_s_type() {
    let host = Host::new().with_source("vectors", VECTORS);
    let forged = "mod vectors;\ndef main :: vectors.Vec 3 = key.seal (length: 3);";
    assert_eq!(
        check(&host, forged),
        [FindingKind::DoesNotFit, FindingKind::Nothing]
    );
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
    let read = "mod data;\ndef main :: Any = data.open data.one;";
    assert_eq!(value(&host, read), "1");
    let own_key = "mod data;\ndef main :: Any = key.open data.one;";
    assert_eq!(
        run(&host, own_key).1,
        [FindingKind::NoSuchBox, FindingKind::Nothing]
    );
}

#[test]
fn a_sealed_box_is_no_field_of_a_record() {
    let host = Host::new().with_source("vectors", VECTORS);
    let members = host.members("vectors").unwrap();
    assert_eq!(members, ["Vec", "zeros", "open", "secret"]);
    let (main, errors) = ran(&host, "def main :: Any = let k = key; (a: 1, k.seal 2);");
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(labels(&main), ["a"]);
}

/// A key written in the type of a given is not the key of the rest of the file, the function
/// the given makes; a key defined before the given is in scope there and opens its values.
#[test]
fn the_type_of_a_given_is_outside_the_function_it_makes() {
    let host = Host::new();
    let own = "given x :: key.seal Num;\ndef main :: Any = x;";
    assert!(check(&host, own).is_empty());
    let functions_key = "given x :: key.seal Num;\ndef main :: Any = key.open x;";
    assert_eq!(
        check(&host, functions_key),
        [FindingKind::NoSuchBox, FindingKind::Nothing]
    );
    let before = "private def k :: (seal: Any -> key.seal Any, open: key.seal Any -> Any) = key;
given x :: k.seal Num;
def main :: Num = k.open x;";
    assert!(check(&host, before).is_empty());
}
