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

use support::{native::times, number};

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
    let host = Host::new().with_source("shapes", "def a :: Num = 1.0;\ndef b :: Num = 2.0;");
    assert_eq!(
        value(&host, "mod shapes;\ndef main :: Any = shapes.b;"),
        "2"
    );
    assert_eq!(
        value(
            &host,
            "mod shapes;\ndef main :: Any = (shapes.a, shapes.b);"
        ),
        "1, 2"
    );
}

#[test]
fn a_module_lists_its_members_in_order() {
    let shapes = "private def hidden :: Num = 3.0;\ndef a :: Num = hidden;\ndef b :: Num = 2.0;";
    let host = Host::new().with_source("shapes", shapes);
    assert_eq!(host.members("shapes").unwrap(), vec!["a", "b"]);
    assert!(host.members("nowhere").is_err());
}

#[test]
fn a_private_definition_is_not_a_member() {
    let host = Host::new().with_source(
        "m",
        "private def hidden :: Num = 3.0;\ndef a :: Num = hidden;",
    );
    assert_eq!(value(&host, "mod m;\ndef main :: Any = m.a;"), "3");
    let (_, errors) = run(&host, "mod m;\ndef main :: Any = m.hidden;").unwrap();
    assert!(
        errors.iter().any(|e| matches!(e, FindingKind::NoSuchBox)),
        "{errors:?}"
    );
}

#[test]
fn a_module_provides_a_type() {
    let colour = "def Rgb :: Univ 1 = (Num, Num, Num);\n\
        def grey :: Num -> Rgb = (v :: Num) => (v, v, v);";
    let host = Host::new().with_source("colour", colour);
    let user = "mod colour;\ndef main :: Any = colour.grey 0.5 :: colour.Rgb;";
    assert_eq!(value(&host, user), "0.5, 0.5, 0.5");
    let (_, errors) = run(&host, "mod colour;\ndef main :: Any = \"a\" :: colour.Rgb;").unwrap();
    assert!(!errors.is_empty());
}

/// A file's givens make it a function of the first, giving a function of the next, and so on;
/// its record is the result of the last.
#[test]
fn a_file_with_givens_is_a_function_of_each_in_turn() {
    let bulb =
        "given p :: (power: Num);\ngiven q :: (size: Num);\ndef main :: Any = (q.size, p.power);";
    let host = Host::new().with_source("bulb", bulb);
    let user = "mod bulb;\ndef main :: Any = (bulb (power: 8.0) (size: 0.5)).main;";
    assert_eq!(value(&host, user), "0.5, 8");
    for wrong in [
        "mod bulb;\ndef main :: Any = (bulb (pow: 8.0) (size: 0.5)).main;",
        "mod bulb;\ndef main :: Any = (bulb (power: 8.0) (power: 0.5)).main;",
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
    let source =
        "given a :: (x: Num);\ngiven b :: (x: Num, y: Num);\ndef main :: Any = (a.x, b.x, b.y);";
    let parsed = parse_file(source, &core_environment(), &Host::new()).unwrap();
    let labels: Vec<_> = parsed.givens.iter().map(|g| g.label.clone()).collect();
    assert_eq!(labels, ["a", "b"]);
}

/// A name is all its definitions in scope, givens too: two givens of one name are two inputs,
/// and the name is the join of their values.
#[test]
fn two_givens_of_one_name_are_two_inputs_whose_values_join() {
    let source = "given x :: Num;\ngiven x :: Num;\ndef main :: Any = x;";
    let (value, errors) = run_on(&Host::new(), source, &[number(1.0), number(2.0)]).unwrap();
    assert_eq!(value, "1 | 2");
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_given_whose_type_uses_a_failed_mod_reports_the_mod_only() {
    let source = "mod nope;\ngiven i :: (x: nope.T);\ndef main :: Any = i.x;";
    let errors = syntax_errors(
        &Host::new().with_source("sdf", "def a :: Num = 1.0;"),
        source,
    );
    assert!(
        matches!(errors.as_slice(), [SyntaxError::UnknownModule { .. }]),
        "{errors:?}"
    );
}

#[test]
fn a_module_the_host_does_not_know_is_an_error_at_its_name() {
    let host = Host::new().with_source("sdf", "def a :: Num = 1.0;");
    let source = "mod nope;\ndef main :: Num = 1.0;";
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
    let host = Host::new().with_source("m", "def a :: Num = 1.0;");
    assert_eq!(
        value(&host, "mod m;\ndef m :: Num = 2.0;\ndef main :: Any = m;"),
        "2 | a: 1"
    );
}

#[test]
fn a_cycle_of_mod_is_an_error_naming_the_cycle() {
    let host = Host::new()
        .with_source("a", "mod b;\ndef x :: Any = b.x;")
        .with_source("b", "mod a;\ndef x :: Any = a.x;");
    let errors = syntax_errors(&host, "mod a;\ndef main :: Any = a.x;");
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
        .with_source("m", "def x :: Num = 1.0;")
        .with_source("a", "mod m;\ndef x :: Num = m.x;")
        .with_source("b", "mod m;\ndef y :: Num = m.x;");
    assert_eq!(
        value(&host, "mod a;\nmod b;\ndef main :: Any = (a.x, b.y);"),
        "1, 1"
    );
    assert_eq!(host.loads(), 3);
}

#[test]
fn an_unchanged_module_is_not_loaded_again_and_a_changed_one_is() {
    let mut host = Host::new()
        .with_source("m", "def x :: Num = 1.0;")
        .with_source("a", "mod m;\ndef x :: Num = m.x;");
    let user = "mod a;\ndef main :: Any = a.x;";
    assert_eq!(value(&host, user), "1");
    let loads = host.loads();
    assert_eq!(value(&host, user), "1");
    assert_eq!(host.loads(), loads);
    host.set_source("m", "def x :: Num = 2.0;");
    assert_eq!(value(&host, user), "2");
    assert_eq!(host.loads(), loads + 2, "m and a, which uses it");
}

/// A native module: a function of the host, `twice`, and a definition over it, `four`.
fn dummy() -> NativeModule {
    NativeModule {
        name: "dummy".into(),
        members: vec![
            times("twice", 2.0),
            ("four".into(), Member::Definition("twice 2.0".into())),
        ],
    }
}

/// A native module's members are its values and its definitions, in order.
#[test]
fn a_native_module_offers_its_values_and_definitions() {
    let host = Host::new().with_native(dummy());
    assert_eq!(
        value(&host, "mod dummy;\ndef main :: Any = dummy.twice 1.5;"),
        "3"
    );
    assert_eq!(
        value(&host, "mod dummy;\ndef main :: Any = dummy.four;"),
        "4"
    );
    assert_eq!(host.members("dummy").unwrap(), vec!["twice", "four"]);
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
    let unparsed = broken("(1.0");
    assert!(
        matches!(&unparsed, Err(ModuleError::Syntax { name, .. }) if name == "broken.wrong"),
        "{unparsed:?}"
    );
    let given = broken("given x :: Num; x");
    assert!(
        matches!(&given, Err(ModuleError::Syntax { name, .. }) if name == "broken.wrong"),
        "{given:?}"
    );
}

#[test]
fn a_file_over_a_native_module_is_the_module_and_reads_its_native_side() {
    let file = "private native mod dummy;\ndef twice :: Num -> Num = dummy.twice;\n\
        def six :: Num = dummy.twice 3.0;";
    let host = Host::new().with_native(dummy()).with_source("dummy", file);
    assert_eq!(
        value(&host, "mod dummy;\ndef main :: Any = dummy.six;"),
        "6"
    );
    assert_eq!(
        value(&host, "mod dummy;\ndef main :: Any = dummy.twice 1.5;"),
        "3"
    );
    // Any file reads the native side so; a name without one is an unknown module.
    let beside = "native mod dummy;\ndef main :: Any = dummy.twice 1.0;";
    assert_eq!(value(&host, beside), "2");
    let none = parse_file(
        "native mod std;\ndef main :: Num = 1.0;",
        &core_environment(),
        &host,
    );
    assert!(none.is_err());
}

#[test]
fn an_unbound_name_a_module_provides_names_that_module() {
    let host = Host::new()
        .with_native(dummy())
        .with_source("other", "def x :: Num = 1.0;");
    let errors = syntax_errors(&host, "def main :: Any = twice 0.0;");
    let [SyntaxError::Unbound { provided_by, .. }] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(provided_by.as_deref(), Some("dummy"));
    assert!(
        errors[0]
            .to_string()
            .contains("the module dummy provides it")
    );
    let errors = syntax_errors(&host, "def main :: Any = x;");
    let [SyntaxError::Unbound { provided_by, .. }] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(provided_by, &None, "a file not loaded yet is not read");
    assert_eq!(value(&host, "mod other;\ndef main :: Any = other.x;"), "1");
    let errors = syntax_errors(&host, "def main :: Any = x;");
    let [SyntaxError::Unbound { provided_by, .. }] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(provided_by.as_deref(), Some("other"));
    let errors = syntax_errors(&host, "def main :: Any = nowhere;");
    assert!(matches!(
        errors.as_slice(),
        [SyntaxError::Unbound {
            provided_by: None,
            ..
        }]
    ));
}

/// A small expression of `x`: tuples, boxes, labels and lookups.
fn expression() -> impl Strategy<Value = String> {
    let leaf = prop_oneof![
        Just("x".to_owned()),
        (-4i32..5).prop_map(|n| format!("({n}.0)")),
    ];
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
        argument in -3i32..4,
    ) {
        let definition = format!("def f :: Num -> Any = (x :: Num) => {body};\n");
        let whole = format!("{definition}def main :: Any = f ({argument}.0);");
        let host = Host::new().with_source("m", &definition);
        let split = format!("mod m;\ndef main :: Any = m.f ({argument}.0);");
        prop_assert_eq!(value(&host, &split), value(&Host::new(), &whole));
    }
}

/// The host serving the module files of the crate.
fn files() -> Host {
    Host::new().with_std()
}

#[test]
fn std_names_the_types_of_data() {
    let source = "given p :: std.data.Layout1;
private def first :: std.data.Layout1 -> Any = (l :: std.data.Layout1) => l.shape;
def main :: Any = first p;";
    assert_eq!(check_errors(&files(), source), vec![]);
}

#[test]
fn a_module_inside_another_holds_types_and_values() {
    let source = "given p :: std.data.Scalar;
def main :: Any = (p.kind, std.data.f32.bits);";
    assert_eq!(check_errors(&files(), source), vec![]);
    let (value, errors) = run(&files(), "def main :: Any = std.data.f32;").unwrap();
    assert_eq!(value, "kind: #float, bits: 32, order: #little");
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_value_that_is_no_layout_does_not_fit_the_name() {
    let source = "given p :: std.data.Scalar;
def main :: Any = p :: std.data.Layout1;";
    assert!(!check_errors(&files(), source).is_empty());
}

#[test]
fn a_file_using_a_module_that_uses_another_checks_again_with_the_same_host() {
    let host = files();
    host.serve_beside(std::path::Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/open.nf"
    )));
    let source = "given p :: std.data.Layout1;
def main :: Any = p.shape;";
    for round in 0..3 {
        assert_eq!(check_errors(&host, source), vec![], "round {round}");
        nagelfluh::editor::editor_graph(source, &host).unwrap();
    }
}

#[test]
fn the_host_tells_the_files_it_read() {
    let directory = std::env::temp_dir().join(format!("nagelfluh-files-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("m.nf"), "def x :: Num = 1.0;").unwrap();
    std::fs::write(directory.join("unused.nf"), "def main :: Any = 2;").unwrap();
    let host = Host::new()
        .with_source("inline", "def y :: Num = 2.0;")
        .with_directory(&directory);
    assert_eq!(
        value(
            &host,
            "mod m;\nmod inline;\ndef main :: Any = (m.x, inline.y);"
        ),
        "1, 2"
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
    let errors = syntax_errors(&host, "def main :: Any = (gone, other);");
    let said: Vec<String> = errors.iter().map(ToString::to_string).collect();
    assert_eq!(said, ["taken away", "other is not defined"]);
}
