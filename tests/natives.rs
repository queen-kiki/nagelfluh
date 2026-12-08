//! Native modules declared with `native def`: a function on data written in Rust for one tuple
//! per argument, typed by its declaration; applied to alternatives, to unknown arguments in a
//! check, and to a literal it gives nothing for; a host checking natives against their
//! declarations; a function no file declares, a declaration no native has, and one with
//! another number of arguments; parameters named in a declared type; a type read as a tuple;
//! an operation on whole sets; `tiny_std`'s text, whole and floating point numbers.

use nagelfluh::{
    host::{Host, ModuleError},
    native::{IntoData, Name, NativeModule},
    parse::{
        Supply, SupplyError, SyntaxError, core_environment, evaluate_parsed, format_file, main_of,
        parse_file, print,
    },
};
use std::sync::Arc;

use nagelfluh_core::{
    data::{Data, DataError, Tuple},
    findings::FindingKind,
    program::Operation,
    run::EvalError,
};

mod support;

use support::kinds;

/// `source` with `tiny_std` in scope and the definitions after it.
fn with_tiny_std(source: &str) -> String {
    format!("mod tiny_std;\nuse tiny_std.*;\n{source}")
}

/// `source` parsed with `host`, then run or checked as `supply` says: its `main` printed, when
/// it has one, and the kinds of the findings.
fn evaluated(host: &Host, source: &str, supply: Supply) -> (String, Vec<FindingKind>) {
    let parsed = parse_file(source, &core_environment(), host)
        .unwrap_or_else(|errors| panic!("{source}: {errors:?}"));
    let outcome = evaluate_parsed(&parsed, supply).expect("the run ends");
    let main = main_of(&outcome.value).map_or_else(String::new, |main| print(&main));
    (main, kinds(&outcome))
}

fn run(source: &str) -> (String, Vec<FindingKind>) {
    let host = Host::new().with_std();
    evaluated(&host, &with_tiny_std(source), Supply::Values(&[]))
}

fn check(source: &str) -> Vec<FindingKind> {
    let host = Host::new().with_std();
    evaluated(&host, &with_tiny_std(source), Supply::Types).1
}

#[test]
fn tiny_std_computes_with_whole_and_floating_point_numbers_and_text() {
    let cases = [
        ("int_add (int #40) (int #2)", "int: #42"),
        ("int_sub (int #2) (int #40)", "int: #-38"),
        ("int_div (int #7) (int #2)", "int: #3"),
        ("int_div (int #7) (int #0)", "int: #0"),
        ("int_less (int #-3) (int #4)", "#true"),
        ("float_div (float #1) (float #4)", "float: #0.25"),
        ("float_less (float #2) (float #1.5)", "#false"),
        ("floor (float #-2.5)", "int: #-3"),
        ("to_float (int #3)", "float: #3"),
        ("length (text #hello)", "int: #5"),
    ];
    for (term, printed) in cases {
        let (value, findings) = run(&format!("def main :: Any = {term};"));
        assert!(value.contains(printed), "{term}: {value}");
        assert!(findings.is_empty(), "{term}: {findings:?}");
    }
}

#[test]
fn a_native_function_of_alternatives_gives_the_alternatives_of_its_results() {
    let (value, findings) = run("def main :: Any = int_add (int #1 | int #2) (int #10);");
    assert!(value.contains("#11") && value.contains("#12"), "{value}");
    assert!(findings.is_empty(), "{findings:?}");
}

/// The check goes by the declaration where the arguments are not known: a function over any
/// whole number has its declared type and finds nothing.
#[test]
fn a_function_over_unknown_arguments_checks_by_the_declaration() {
    let source = "def double :: Int -> Int = (n :: Int) => int_add n n;\n\
        def main :: Int = double (int #21);";
    assert_eq!(check(source), []);
    assert!(run(source).0.contains("int: #42"));
}

/// A literal the native gives nothing for is known in the check, so the check finds it.
#[test]
fn a_literal_a_native_gives_nothing_for_is_found_in_the_check() {
    let found = check("def main :: Any = int #hello;");
    assert!(found.contains(&FindingKind::ArgumentDropped), "{found:?}");
}

/// A module whose function `wrong` does not keep its declaration: it gives a box where its
/// declaration says a name.
fn lying() -> (Host, &'static str) {
    let module = NativeModule::new("lying")
        .function("wrong", |name: Name| {
            name.into_data().boxed(Some("b".into()))
        })
        .function("right", |name: Name| name);
    let file = "native def wrong :: Atom@1 -> lift (#a | #b);\n\
        native def right :: Atom@1 -> Atom@1;";
    let host = Host::new().with_native(module).with_source("lying", file);
    (host, "mod lying;\ndef main :: Atom* = lying.wrong #a;")
}

#[test]
fn a_host_checking_natives_fails_where_one_breaks_its_declaration() {
    let (host, user) = lying();
    let parsed = parse_file(user, &core_environment(), &host).unwrap();
    assert!(evaluate_parsed(&parsed, Supply::Values(&[])).is_ok());
    let (checking, user) = lying();
    let checking = checking.checking_natives();
    let parsed = parse_file(user, &core_environment(), &checking).unwrap();
    let error = evaluate_parsed(&parsed, Supply::Values(&[])).unwrap_err();
    let broken = matches!(
        &error,
        SupplyError::Stopped(EvalError::Data(DataError::Broken { operation, .. }))
            if operation == "lying.wrong"
    );
    assert!(broken, "{error:?}");
}

#[test]
fn a_native_function_no_file_declares_is_its_modules_error() {
    let module = NativeModule::new("half").function("same", |name: Name| name);
    let host = Host::new()
        .with_native(module)
        .with_source("half", "def x :: Atom@1 = #x;");
    let members = host.members("half");
    assert!(
        matches!(&members, Err(ModuleError::Undeclared { member, .. }) if member == "same"),
        "{members:?}"
    );
}

#[test]
fn a_declaration_without_its_native_or_its_arity_is_an_error() {
    let module = NativeModule::new("one").function("same", |name: Name| name);
    let file = "native def other :: Atom@1 -> Atom@1;\n\
        native def same :: Atom@1 -> Atom@1 -> Atom@1;";
    let host = Host::new().with_native(module).with_source("one", file);
    let errors = parse_file(
        "mod one;\ndef main :: Atom@1 = #a;",
        &core_environment(),
        &host,
    )
    .expect_err("the module does not load");
    let [SyntaxError::Module { error, .. }] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    let ModuleError::Syntax { errors, .. } = &**error else {
        panic!("{error:?}")
    };
    let messages: Vec<String> = errors.iter().map(ToString::to_string).collect();
    assert_eq!(
        messages,
        ["no native other", "native same takes 1 argument(s)"]
    );
}

#[test]
fn a_native_def_and_a_number_after_hash_format_as_written() {
    let source = "native def int :: Name -> Int;\ndef two :: Any = int #2;\n";
    assert_eq!(format_file(source).unwrap(), source);
}

/// A module whose members are written in the types they are declared with: `pick` takes a
/// second argument of what its first argument is, `raw` reads a type as a tuple, `boxed` and
/// `boxed_each` box their argument, on whole sets and one tuple at a time.
fn probe() -> Host {
    let module = NativeModule::new("probe")
        .function("same", |name: Name| name)
        .function("pick", |_: Name, second: Name| second)
        .function("raw", |tuple: Tuple| tuple)
        .operation("boxed", 1, Arc::new(Boxing))
        .function("boxed_each", |tuple: Tuple| {
            tuple.into_data().boxed(Some("b".into()))
        });
    let file = "native def same :: (x :: Atom@1) -> x;\n\
        native def pick :: (x :: Atom@1) -> x -> x;\n\
        native def raw :: Type -> Type;\n\
        native def boxed :: Atom@1 -> Any;\n\
        native def boxed_each :: Atom@1 -> Any;";
    Host::new()
        .with_std()
        .with_native(module)
        .with_source("probe", file)
        .checking_natives()
}

/// Boxes all of its argument under `b`.
#[derive(Debug)]
struct Boxing;

impl Operation for Boxing {
    fn name(&self) -> &str {
        "boxing"
    }

    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError> {
        let [_, argument] = arguments else {
            return Ok(Data::nothing());
        };
        Ok(argument.boxed(Some("b".into())))
    }
}

/// In a declared type, a named parameter is its argument lifted, as in any function type: the
/// result of `same` is what it is given, and `pick` takes a second argument within its first.
#[test]
fn a_declaration_may_name_its_parameters_in_the_types_after_them() {
    let host = probe();
    let user = |main: &str| format!("mod probe;\ndef main :: Any = {main};");
    let ran = evaluated(&host, &user("probe.same #a"), Supply::Values(&[]));
    assert_eq!(ran, ("#a".to_owned(), vec![]));
    let ran = evaluated(&host, &user("probe.pick #a #a"), Supply::Values(&[]));
    assert_eq!(ran, ("#a".to_owned(), vec![]));
    let (_, found) = evaluated(&host, &user("probe.pick #a #b"), Supply::Values(&[]));
    assert!(found.contains(&FindingKind::ArgumentDropped), "{found:?}");
}

#[test]
fn a_native_reads_a_type_given_as_a_tuple() {
    let source = "mod probe;\ndef main :: Type = probe.raw (lift #a);";
    let ran = evaluated(&probe(), source, Supply::Values(&[]));
    assert_eq!(ran, ("#a@1".to_owned(), vec![]));
}

/// Given a type, an operation on whole sets gives what it makes of it, where a function on one
/// tuple gives its declared result type: so only the first fits the narrower type.
#[test]
fn an_operation_on_whole_sets_is_more_precise_on_a_type() {
    let narrower = |member: &str| {
        let source = format!(
            "mod probe;\ndef f :: Atom@1 -> (b: Atom@1) = (x :: Atom@1) => probe.{member} x;"
        );
        evaluated(&probe(), &source, Supply::Types).1
    };
    assert_eq!(narrower("boxed"), []);
    assert!(narrower("boxed_each").contains(&FindingKind::DoesNotFit));
}
