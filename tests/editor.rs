//! The checked projection of a program the language server reads (`editor_graph`): a node per
//! given and definition, each with its checked type and the findings in its statement; a
//! function's parameters; what the file's `main` is and what each place is, a value where no
//! input is read, else a type. And the outline and uses it rests on, also of files that do
//! not parse.

use nagelfluh::{
    editor::{EditorGraph, EditorNode, Preview, editor_graph},
    host::Host,
    parse::{ArgumentForm, outline, print, print_type, uses_of},
};
use nagelfluh_core::findings::FindingKind;

const SOURCE: &str = "given in :: (x: Num);
def double :: Num -> Num -> (Num, Num) = (v :: Num) => (w :: Num) => (v, w);
def y :: Any = double in.x 2;
def bad :: Any = ((t :: Text) => t) 1;
def main :: Any = (y, 1);";

/// A syntax error in `c`, between definitions that parse.
const BROKEN: &str = "mod m;
def a :: Any = 1.0;
def b :: Any = (a, 2.0);
def c :: Any = (a, b;
def d :: Any = b.0;
def e :: Any = m.twice d;
def main :: Any = e;";

/// The module `BROKEN` loads.
fn module() -> Host {
    Host::new().with_source(
        "m",
        "def twice :: Any -> (Any, Any) = (x :: Any) => (x, x);",
    )
}

fn node<'g>(graph: &'g EditorGraph, key: &str) -> &'g EditorNode {
    let found = graph.nodes.iter().find(|n| n.key == key);
    found.unwrap_or_else(|| panic!("no node {key}"))
}

#[test]
fn givens_and_definitions_are_nodes_with_checked_types() {
    let graph = editor_graph(SOURCE, &Host::new()).unwrap();
    let keys: Vec<&str> = graph.nodes.iter().map(|n| n.key.as_str()).collect();
    assert_eq!(keys, ["given in", "double", "y", "bad", "main"]);
    assert_eq!(node(&graph, "given in").ty, "x: Num");
    assert_eq!(node(&graph, "y").ty, "Num, 2@1");
    assert_eq!(node(&graph, "main").ty, "Num, 2@1, 1@1");
}

#[test]
fn findings_sit_on_the_nodes_they_fall_in() {
    let graph = editor_graph(SOURCE, &Host::new()).unwrap();
    let kinds: Vec<FindingKind> = node(&graph, "bad")
        .findings
        .iter()
        .map(|f| f.kind)
        .collect();
    // `1` is dropped, so `bad` is nothing, which is a finding of its own.
    assert_eq!(kinds, [FindingKind::ArgumentDropped, FindingKind::Nothing]);
    for key in ["given in", "double", "y", "main"] {
        assert!(node(&graph, key).findings.is_empty(), "{key}");
    }
    assert!(graph.findings.is_empty());
}

/// Types are shown as they are written: a parameter's as its domain, a function's as an arrow.
#[test]
fn a_function_has_its_parameters() {
    let graph = editor_graph(SOURCE, &Host::new()).unwrap();
    let inner = node(&graph, "double").inner.as_ref().unwrap();
    let parameters: Vec<(&str, &str)> = inner
        .parameters
        .iter()
        .map(|(name, ty)| (name.as_str(), ty.as_str()))
        .collect();
    assert_eq!(parameters, [("v", "Num"), ("w", "Num")]);
    assert_eq!(node(&graph, "double").ty, "Num -> Num -> (Num, Num)");
    assert!(node(&graph, "y").inner.is_none());
}

#[test]
fn what_reads_no_input_previews_as_its_value_and_the_rest_as_its_type() {
    let source = "def a :: Any = ((x :: Any) => x) 3;\ndef main :: Any = {a};";
    let graph = editor_graph(source, &Host::new()).unwrap();
    assert!(matches!(&graph.provided, Some(Preview::Value(v)) if print(v) == "{3}"));
    let applied = graph
        .previews
        .iter()
        .find(|(span, _)| &source[span.clone()] == "((x :: Any) => x) 3");
    assert!(matches!(applied, Some((_, Preview::Value(v))) if print(v) == "3"));
    // Without `bad`, which is nothing and so makes the whole file nothing.
    let clean = SOURCE.replace("def bad :: Any = ((t :: Text) => t) 1;\n", "");
    let graph = editor_graph(&clean, &Host::new()).unwrap();
    let Some(Preview::Type(provided)) = &graph.provided else {
        panic!("main reads an input");
    };
    assert_eq!(print_type(provided), "Num, 2@1, 1@1");
}

#[test]
fn the_outline_of_a_file_with_a_syntax_error_keeps_the_definitions_around_it() {
    let found = outline(BROKEN);
    assert!(!found.errors.is_empty());
    let names: Vec<&str> = found.definitions.iter().map(|d| d.name.as_str()).collect();
    assert_eq!(names, ["a", "b", "d", "e", "main"]);
    assert_eq!(found.uses[0].name, "m");
    let e = &found.definitions[3];
    assert_eq!(
        &BROKEN[e.statement_span.clone()],
        "def e :: Any = m.twice d;"
    );
    let call = e.value.call.as_ref().unwrap();
    assert_eq!(call.head, "m.twice");
    assert_eq!(call.arguments[0].form, ArgumentForm::Name("d".into()));
    // `b` where it is defined and where `d` reads it: `c`, which does not parse, is skipped
    // whole.
    let uses: Vec<usize> = uses_of(BROKEN, "b").iter().map(|s| s.start).collect();
    let defined = BROKEN.find("b ::").unwrap();
    let read = BROKEN.find("b.0").unwrap();
    assert_eq!(uses, [defined, read]);
    let graph = editor_graph(BROKEN, &module()).unwrap();
    assert!(!graph.errors.is_empty());
    assert_eq!(node(&graph, "e").ty, "Num, Num");
}

#[test]
fn a_line_that_is_no_definition_is_skipped() {
    let source = "def a :: Any = 1.0;\nthis is not one;\ndef b :: Any = a;\ndef main :: Any = b;";
    let found = outline(source);
    let names: Vec<&str> = found.definitions.iter().map(|d| d.name.as_str()).collect();
    assert_eq!(names, ["a", "b", "main"]);
    assert_eq!(found.errors.len(), 1);
    assert_eq!(uses_of(source, "a").len(), 2);
}

#[test]
fn the_outline_has_the_arguments_of_a_call_and_main() {
    let source = "def f :: Any = clamp (0.1, 0.2) x 2.0;\ndef main :: Any = f;";
    let found = outline(source);
    let call = found.definitions[0].value.call.as_ref().unwrap();
    let written: Vec<&str> = call
        .arguments
        .iter()
        .map(|a| &source[a.span.clone()])
        .collect();
    assert_eq!(written, ["(0.1, 0.2)", "x", "2.0"]);
    let forms: Vec<&ArgumentForm> = call.arguments.iter().map(|a| &a.form).collect();
    assert_eq!(
        forms,
        [
            &ArgumentForm::Expression,
            &ArgumentForm::Name("x".into()),
            &ArgumentForm::Number(2.0)
        ]
    );
    let main = &found.definitions[1];
    assert_eq!(main.name, "main");
    assert_eq!(&source[main.statement_span.clone()], "def main :: Any = f;");
}

/// A name is all its definitions in scope, so a parameter or an inner definition of the same
/// name does not hide the outer one: its uses there are uses of it too.
#[test]
fn uses_of_a_name_reach_through_parameters_and_skip_labels() {
    let source = "def size :: Num = 0.3;
def grow :: Num -> (Num, Num) = (size :: Num) => (size, 2.0);
def rec :: Any = (size: size, other: 1.0);
def inner :: Num -> (Num, Num) = (x :: Num) => (let size = x; (size, 1.0));
def main :: Any = (grow size, rec.size, inner size);";
    let uses: Vec<usize> = uses_of(source, "size").iter().map(|s| s.start).collect();
    let lines: Vec<&str> = uses
        .iter()
        .map(|&at| source[..at].lines().last().unwrap_or(""))
        .collect();
    assert_eq!(uses.len(), 6, "{lines:?}");
}
