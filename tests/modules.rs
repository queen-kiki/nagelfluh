//! Modules: files using files through a host, by label; files with givens as functions of each
//! in turn; givens of one name joining; unknown modules, cycles, evaluation once and the cache by
//! content; native modules'
//! values and definitions, and a native definition that fails; the hint naming the module that
//! provides an unbound name; a program split into a module and its user has the value of the
//! program in one file; `std` checked through a host; the files a host read; why a name is not
//! defined, as the host's owner says.

use nagelfluh::{
    host::{Host, ModuleError},
    native::{Member, NativeModule},
    parse::{
        Severity, Supply, SyntaxError, core_environment, evaluate_parsed, main_of, parse_file,
        print, severity,
    },
};
use nagelfluh_core::{findings::FindingKind, value::Value};
use proptest::prelude::*;

mod support;

use support::{name, native::wrap};

/// The `main` of `source` run with no inputs, printed, and the kinds of its error findings.
fn run(host: &Host, source: &str) -> Result<(String, Vec<FindingKind>), Vec<SyntaxError>> {
    run_on(host, source, &[])
}

/// The `main` of `source` run on `inputs`, one per given, printed, and the kinds of its error
/// findings.
fn run_on(
    host: &Host,
    source: &str,
    inputs: &[Value],
) -> Result<(String, Vec<FindingKind>), Vec<SyntaxError>> {
    let parsed = parse_file(source, &core_environment(), host)?;
    let ran = evaluate_parsed(&parsed, Supply::Values(inputs)).unwrap();
    let errors = ran
        .findings
        .iter()
        .filter(|f| severity(f.kind) == Severity::Error)
        .map(|f| f.kind)
        .collect();
    let main = main_of(&ran.value).unwrap_or(ran.value);
    Ok((print(&main), errors))
}

fn value(host: &Host, source: &str) -> String {
    let (value, errors) = run(host, source).unwrap();
    assert!(errors.is_empty(), "{errors:?}");
    value
}

fn syntax_errors(host: &Host, source: &str) -> Vec<SyntaxError> {
    run(host, source).unwrap_err()
}

/// The kinds of the error findings of checking `source`: running it on the types of its givens.
fn check_errors(host: &Host, source: &str) -> Vec<FindingKind> {
    let parsed = parse_file(source, &core_environment(), host).unwrap();
    let checked = evaluate_parsed(&parsed, Supply::Types).unwrap();
    checked
        .findings
        .into_iter()
        .filter(|f| severity(f.kind) == Severity::Error)
        .map(|f| f.kind)
        .collect()
}

#[test]
fn a_file_uses_a_file_and_reads_its_members_by_label() {
    let host = Host::new().with_source("shapes", "def a :: Atom@1 = #a;\ndef b :: Atom@1 = #b;");
    assert_eq!(
        value(&host, "mod shapes;\ndef main :: Atom* = shapes.b;"),
        "#b"
    );
    assert_eq!(
        value(
            &host,
            "mod shapes;\ndef main :: Atom* = (shapes.a, shapes.b);"
        ),
        "#a, #b"
    );
}

#[test]
fn a_module_lists_its_members_in_order() {
    let shapes =
        "private def hidden :: Atom@1 = #c;\ndef a :: Atom@1 = hidden;\ndef b :: Atom@1 = #b;";
    let host = Host::new().with_source("shapes", shapes);
    assert_eq!(host.members("shapes").unwrap(), vec!["a", "b"]);
    assert!(host.members("nowhere").is_err());
}

#[test]
fn a_private_definition_is_not_a_member() {
    let host = Host::new().with_source(
        "m",
        "private def hidden :: Atom@1 = #c;\ndef a :: Atom@1 = hidden;",
    );
    assert_eq!(value(&host, "mod m;\ndef main :: Atom* = m.a;"), "#c");
    let (_, errors) = run(&host, "mod m;\ndef main :: Atom* = m.hidden;").unwrap();
    assert!(
        errors.iter().any(|e| matches!(e, FindingKind::NoSuchBox)),
        "{errors:?}"
    );
}

#[test]
fn a_module_provides_a_type() {
    let colour = "def Shade :: Univ@1 = lift (#dark | #light);\n\
        def Rgb :: Univ@1 = (Shade, Shade, Shade);\n\
        def grey :: Shade -> Rgb = (v :: Shade) => (v, v, v);";
    let host = Host::new().with_source("colour", colour);
    let user = "mod colour;\ndef main :: Atom* = colour.grey #dark :: colour.Rgb;";
    assert_eq!(value(&host, user), "#dark, #dark, #dark");
    let (_, errors) = run(
        &host,
        "mod colour;\ndef main :: Atom* = #dark :: colour.Rgb;",
    )
    .unwrap();
    assert!(!errors.is_empty());
}

/// A file's givens make it a function of the first, giving a function of the next, and so on;
/// its record is the result of the last.
#[test]
fn a_file_with_givens_is_a_function_of_each_in_turn() {
    let bulb = "given p :: (power: Atom@1);\ngiven q :: (size: Atom@1);\ndef main :: Atom* = (q.size, p.power);";
    let host = Host::new().with_source("bulb", bulb);
    let user = "mod bulb;\ndef main :: Atom* = (bulb (power: #high) (size: #small)).main;";
    assert_eq!(value(&host, user), "#small, #high");
    for wrong in [
        "mod bulb;\ndef main :: Atom* = (bulb (pow: #high) (size: #small)).main;",
        "mod bulb;\ndef main :: Atom* = (bulb (power: #high) (power: #small)).main;",
    ] {
        let (_, errors) = run(&host, wrong).unwrap();
        assert!(
            errors
                .iter()
                .any(|e| matches!(e, FindingKind::ArgumentDropped)),
            "{wrong}: {errors:?}"
        );
    }
}

#[test]
fn each_given_is_one_input_in_order() {
    let source = "given a :: (x: Atom@1);\ngiven b :: (x: Atom@1, y: Atom@1);\ndef main :: Atom* = (a.x, b.x, b.y);";
    let parsed = parse_file(source, &core_environment(), &Host::new()).unwrap();
    let labels: Vec<_> = parsed.givens.iter().map(|g| g.label.clone()).collect();
    assert_eq!(labels, ["a", "b"]);
}

/// A name is all its definitions in scope, givens too: two givens of one name are two inputs,
/// and the name is the join of their values.
#[test]
fn two_givens_of_one_name_are_two_inputs_whose_values_join() {
    let source = "given x :: Atom@1;\ngiven x :: Atom@1;\ndef main :: Atom* = x;";
    let (value, errors) = run_on(&Host::new(), source, &[name("a"), name("b")]).unwrap();
    assert_eq!(value, "#a | #b");
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_given_whose_type_uses_a_failed_mod_reports_the_mod_only() {
    let source = "mod nope;\ngiven i :: (x: nope.T);\ndef main :: Atom* = i.x;";
    let errors = syntax_errors(
        &Host::new().with_source("sdf", "def a :: Atom@1 = #a;"),
        source,
    );
    assert!(
        matches!(errors.as_slice(), [SyntaxError::UnknownModule { .. }]),
        "{errors:?}"
    );
}

#[test]
fn a_module_the_host_does_not_know_is_an_error_at_its_name() {
    let host = Host::new().with_source("sdf", "def a :: Atom@1 = #a;");
    let source = "mod nope;\ndef main :: Atom@1 = #a;";
    let errors = syntax_errors(&host, source);
    let [SyntaxError::UnknownModule { name, span, known }] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!((name.as_str(), &source[span.clone()]), ("nope", "nope"));
    assert_eq!(known, &["sdf".to_owned()]);
}

/// A name is all its definitions in scope: a definition of a module's name joins it.
#[test]
fn a_definition_of_a_module_s_name_joins_it() {
    let host = Host::new().with_source("m", "def a :: Atom@1 = #a;");
    assert_eq!(
        value(
            &host,
            "mod m;\ndef m :: Atom@1 = #b;\ndef main :: Atom* = m;"
        ),
        "#b | a: #a"
    );
}

#[test]
fn a_cycle_of_mod_is_an_error_naming_the_cycle() {
    let host = Host::new()
        .with_source("a", "mod b;\ndef x :: Atom* = b.x;")
        .with_source("b", "mod a;\ndef x :: Atom* = a.x;");
    let errors = syntax_errors(&host, "mod a;\ndef main :: Atom* = a.x;");
    let [SyntaxError::Module { error, .. }] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(
        **error,
        ModuleError::Cycle {
            cycle: vec!["a".into(), "b".into(), "a".into()]
        }
    );
}

#[test]
fn a_module_used_twice_is_evaluated_once() {
    let host = Host::new()
        .with_source("m", "def x :: Atom@1 = #a;")
        .with_source("a", "mod m;\ndef x :: Atom@1 = m.x;")
        .with_source("b", "mod m;\ndef y :: Atom@1 = m.x;");
    assert_eq!(
        value(&host, "mod a;\nmod b;\ndef main :: Atom* = (a.x, b.y);"),
        "#a, #a"
    );
    assert_eq!(host.loads(), 3);
}

#[test]
fn an_unchanged_module_is_not_loaded_again_and_a_changed_one_is() {
    let mut host = Host::new()
        .with_source("m", "def x :: Atom@1 = #a;")
        .with_source("a", "mod m;\ndef x :: Atom@1 = m.x;");
    let user = "mod a;\ndef main :: Atom* = a.x;";
    assert_eq!(value(&host, user), "#a");
    let loads = host.loads();
    assert_eq!(value(&host, user), "#a");
    assert_eq!(host.loads(), loads);
    host.set_source("m", "def x :: Atom@1 = #b;");
    assert_eq!(value(&host, user), "#b");
    assert_eq!(host.loads(), loads + 2, "m and a, which uses it");
}

/// A native module: a function of the host, `wrap`, and a definition over it, `wrapped`.
fn dummy() -> NativeModule {
    NativeModule {
        name: "dummy".into(),
        members: vec![
            wrap("wrap", "w"),
            ("wrapped".into(), Member::Definition("wrap #a".into())),
        ],
    }
}

/// A native module's members are its values and its definitions, in order.
#[test]
fn a_native_module_offers_its_values_and_definitions() {
    let host = Host::new().with_native(dummy());
    assert_eq!(
        value(&host, "mod dummy;\ndef main :: Atom* = dummy.wrap #b;"),
        "w: #b"
    );
    assert_eq!(
        value(&host, "mod dummy;\ndef main :: Atom* = dummy.wrapped;"),
        "w: #a"
    );
    assert_eq!(host.members("dummy").unwrap(), vec!["wrap", "wrapped"]);
}

/// A native definition that does not parse is its module's error, which names the member. A
/// definition is a term, and a given is no statement of a term.
#[test]
fn a_native_definition_that_fails_is_its_modules_error() {
    let broken = |source: &str| {
        let wrong = ("wrong".to_owned(), Member::Definition(source.into()));
        let module = NativeModule {
            name: "broken".into(),
            members: vec![wrong],
        };
        Host::new().with_native(module).members("broken")
    };
    let unparsed = broken("(#a");
    assert!(
        matches!(&unparsed, Err(ModuleError::Syntax { name, .. }) if name == "broken.wrong"),
        "{unparsed:?}"
    );
    let given = broken("given x :: Atom@1; x");
    assert!(
        matches!(&given, Err(ModuleError::Syntax { name, .. }) if name == "broken.wrong"),
        "{given:?}"
    );
}

#[test]
fn a_file_over_a_native_module_is_the_module_and_reads_its_native_side() {
    let file = "private native mod dummy;\ndef wrap :: Atom@1 -> Atom* = dummy.wrap;\n\
        def wrapped :: Atom* = dummy.wrap #c;";
    let host = Host::new().with_native(dummy()).with_source("dummy", file);
    assert_eq!(
        value(&host, "mod dummy;\ndef main :: Atom* = dummy.wrapped;"),
        "w: #c"
    );
    assert_eq!(
        value(&host, "mod dummy;\ndef main :: Atom* = dummy.wrap #b;"),
        "w: #b"
    );
    // Atom* file reads the native side so; a name without one is an unknown module.
    let beside = "native mod dummy;\ndef main :: Atom* = dummy.wrap #a;";
    assert_eq!(value(&host, beside), "w: #a");
    let none = parse_file(
        "native mod std;\ndef main :: Atom@1 = #a;",
        &core_environment(),
        &host,
    );
    assert!(none.is_err());
}

#[test]
fn an_unbound_name_a_module_provides_names_that_module() {
    let host = Host::new()
        .with_native(dummy())
        .with_source("other", "def x :: Atom@1 = #a;");
    let errors = syntax_errors(&host, "def main :: Atom* = wrap #a;");
    let [SyntaxError::Unbound { provided_by, .. }] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(provided_by.as_deref(), Some("dummy"));
    assert!(
        errors[0]
            .to_string()
            .contains("the module dummy provides it")
    );
    let errors = syntax_errors(&host, "def main :: Atom* = x;");
    let [SyntaxError::Unbound { provided_by, .. }] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(provided_by, &None, "a file not loaded yet is not read");
    assert_eq!(
        value(&host, "mod other;\ndef main :: Atom* = other.x;"),
        "#a"
    );
    let errors = syntax_errors(&host, "def main :: Atom* = x;");
    let [SyntaxError::Unbound { provided_by, .. }] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(provided_by.as_deref(), Some("other"));
    let errors = syntax_errors(&host, "def main :: Atom* = nowhere;");
    assert!(matches!(
        errors.as_slice(),
        [SyntaxError::Unbound {
            provided_by: None,
            ..
        }]
    ));
}

/// One of a few names.
fn a_name() -> impl Strategy<Value = String> {
    (0u8..4).prop_map(|n| format!("#n{n}"))
}

/// A small expression of `x`: tuples, boxes, labels and lookups.
fn expression() -> impl Strategy<Value = String> {
    let leaf = prop_oneof![Just("x".to_owned()), a_name()];
    leaf.prop_recursive(4, 16, 2, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(|(a, b)| format!("({a}, {b})")),
            inner.clone().prop_map(|a| format!("{{{a}}}")),
            inner.clone().prop_map(|a| format!("(l: {a})")),
            (inner.clone(), inner).prop_map(|(a, b)| format!("((l: {a}, m: {b}).m)")),
        ]
    })
}

proptest! {
    #[test]
    fn a_program_split_into_a_module_and_its_user_has_its_value(
        body in expression(),
        argument in a_name(),
    ) {
        let definition = format!("def f :: Atom@1 -> Atom* = (x :: Atom@1) => {body};\n");
        let whole = format!("{definition}def main :: Atom* = f {argument};");
        let host = Host::new().with_source("m", &definition);
        let split = format!("mod m;\ndef main :: Atom* = m.f {argument};");
        prop_assert_eq!(value(&host, &split), value(&Host::new(), &whole));
    }
}

/// The host serving the module files of the crate.
fn files() -> Host {
    Host::new().with_std()
}

#[test]
fn std_names_the_types_of_its_prelude() {
    let source = "given p :: std.prelude.Type;
private def first :: std.prelude.Type -> Any = (t :: std.prelude.Type) => t;
def main :: Any = first p;";
    assert_eq!(check_errors(&files(), source), vec![]);
}

#[test]
fn a_module_inside_another_holds_its_definitions() {
    let (value, errors) = run(&files(), "def main :: Any = std.prelude.Type;").unwrap();
    assert_eq!(value, "Univ@1");
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_value_that_is_no_type_does_not_fit_the_name() {
    let source = "def main :: std.prelude.Type = #a;";
    assert!(!check_errors(&files(), source).is_empty());
}

#[test]
fn a_file_using_a_module_that_uses_another_checks_again_with_the_same_host() {
    let host = files();
    host.serve_beside(std::path::Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/open.nf"
    )));
    let source = "given p :: std.prelude.Type;
def main :: Any = p;";
    for round in 0..3 {
        assert_eq!(check_errors(&host, source), vec![], "round {round}");
        nagelfluh::editor::editor_graph(source, &host).unwrap();
    }
}

#[test]
fn the_host_tells_the_files_it_read() {
    let directory = std::env::temp_dir().join(format!("nagelfluh-files-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("m.nf"), "def x :: Atom@1 = #a;").unwrap();
    std::fs::write(directory.join("unused.nf"), "def main :: Atom* = #b;").unwrap();
    let host = Host::new()
        .with_source("inline", "def y :: Atom@1 = #b;")
        .with_directory(&directory);
    assert_eq!(
        value(
            &host,
            "mod m;\nmod inline;\ndef main :: Atom* = (m.x, inline.y);"
        ),
        "#a, #b"
    );
    assert_eq!(host.files(), [directory.join("m.nf")]);
    std::fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn the_host_s_owner_says_why_a_name_is_not_defined() {
    let mut host = Host::new();
    host.set_absent(Box::new(|name| {
        (name == "gone").then(|| "taken away".to_owned())
    }));
    let errors = syntax_errors(&host, "def main :: Atom* = (gone, other);");
    let said: Vec<String> = errors.iter().map(ToString::to_string).collect();
    assert_eq!(said, ["taken away", "other is not defined"]);
}

/// `Any` is the prelude's, every piece of data on any levels; without it, it is not defined.
#[test]
fn the_prelude_defines_any() {
    let source =
        "def a :: Any = (#a, #b@1);\ndef f :: Any -> Any = x => x;\ndef main :: Any = f a;";
    assert_eq!(run(&files(), source).unwrap(), ("#a, #b@1".into(), vec![]));
    let without = parse_file(
        "#![no_std]\ndef a :: Any = #a;",
        &core_environment(),
        &files(),
    );
    assert!(
        matches!(without.unwrap_err().as_slice(), [SyntaxError::Unbound { name, .. }] if name == "Any")
    );
}
