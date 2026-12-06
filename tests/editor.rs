//! The checked projection of a program the language server reads (`editor_graph`): a node per
//! given, definition and the result, each with its checked type and the findings in its
//! statement; a function's parameters; what the program provides and what each place is, a
//! value where no input is read, else a type. And the outline and uses it rests on, also of
//! files that do not parse.

use nagelfluh::{
    editor::{EditorGraph, EditorNode, Preview, RESULT, editor_graph},
    host::Host,
    parse::{ArgumentForm, outline, print, print_type, uses_of},
};
use nagelfluh_core::findings::FindingKind;

const SOURCE: &str = "in = given (x: Num);
double = (v :: Num) => (w :: Num) => v * w;
y = double in.x 2;
bad = ((t :: Text) => t) 1;
provide y + 1";

/// A syntax error in `c`, between definitions that parse.
const BROKEN: &str = "use std;
use math;
a = 1.0;
b = a + 2.0;
c = (a, b;
d = b * 3.0;
e = math.sin d;
provide e";

fn node<'g>(graph: &'g EditorGraph, key: &str) -> &'g EditorNode {
    let found = graph.nodes.iter().find(|n| n.key == key);
    found.unwrap_or_else(|| panic!("no node {key}"))
}

#[test]
fn givens_definitions_and_the_result_are_nodes_with_checked_types() {
    let graph = editor_graph(SOURCE, &Host::new()).unwrap();
    let keys: Vec<&str> = graph.nodes.iter().map(|n| n.key.as_str()).collect();
    assert_eq!(keys, ["given x", "in", "double", "y", "bad", RESULT]);
    assert_eq!(node(&graph, "given x").ty, "Num");
    assert_eq!(node(&graph, "in").ty, "x: Num");
    assert_eq!(node(&graph, "y").ty, "Num");
    assert_eq!(node(&graph, RESULT).ty, "Num");
}

#[test]
fn findings_sit_on_the_nodes_they_fall_in() {
    let graph = editor_graph(SOURCE, &Host::new()).unwrap();
    let kinds: Vec<FindingKind> = node(&graph, "bad")
        .findings
        .iter()
        .map(|f| f.kind)
        .collect();
    assert_eq!(kinds, [FindingKind::ArgumentDropped]);
    for key in ["given x", "in", "double", "y", RESULT] {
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
    assert_eq!(node(&graph, "double").ty, "Num -> Num -> Num");
    assert!(node(&graph, "y").inner.is_none());
}

#[test]
fn what_reads_no_input_previews_as_its_value_and_the_rest_as_its_type() {
    let source = "a = 1 + 2;\nprovide a * 2";
    let graph = editor_graph(source, &Host::new()).unwrap();
    assert!(matches!(&graph.provided, Some(Preview::Value(v)) if print(v) == "6"));
    let sum = graph
        .previews
        .iter()
        .find(|(span, _)| &source[span.clone()] == "+");
    assert!(matches!(sum, Some((_, Preview::Value(v))) if print(v) == "3"));
    let graph = editor_graph(SOURCE, &Host::new()).unwrap();
    assert!(matches!(&graph.provided, Some(Preview::Type(t)) if print_type(t) == "Num"));
}

#[test]
fn the_outline_of_a_file_with_a_syntax_error_keeps_the_definitions_around_it() {
    let found = outline(BROKEN);
    assert!(!found.errors.is_empty());
    let names: Vec<&str> = found.definitions.iter().map(|d| d.name.as_str()).collect();
    assert_eq!(names, ["a", "b", "c", "d", "e"]);
    assert_eq!(found.uses[0].name, "std");
    let e = &found.definitions[4];
    assert_eq!(&BROKEN[e.statement_span.clone()], "e = math.sin d;");
    let call = e.value.call.as_ref().unwrap();
    assert_eq!(call.head, "math.sin");
    assert_eq!(call.arguments[0].form, ArgumentForm::Name("d".into()));
    assert!(found.provided.is_some());
    // `b` is read by `d`, and by `c`, whose value did not parse.
    let uses: Vec<&str> = uses_of(BROKEN, "b")
        .iter()
        .map(|s| &BROKEN[s.clone()])
        .collect();
    assert_eq!(uses, ["b", "b"]);
    let graph = editor_graph(BROKEN, &Host::new().with_std()).unwrap();
    assert!(!graph.errors.is_empty());
    assert_eq!(node(&graph, "e").ty, "Num");
}

#[test]
fn a_line_that_is_no_definition_is_skipped() {
    let source = "a = 1.0;\nthis is not one;\nb = a;\nprovide b";
    let found = outline(source);
    let names: Vec<&str> = found.definitions.iter().map(|d| d.name.as_str()).collect();
    assert_eq!(names, ["a", "b"]);
    assert_eq!(found.errors.len(), 1);
    assert_eq!(uses_of(source, "a").len(), 2);
}

#[test]
fn the_outline_has_the_arguments_of_a_call_and_the_provide() {
    let source = "f = clamp (0.1 + 0.2) x 2.0;\nprovide f";
    let found = outline(source);
    let call = found.definitions[0].value.call.as_ref().unwrap();
    let written: Vec<&str> = call
        .arguments
        .iter()
        .map(|a| &source[a.span.clone()])
        .collect();
    assert_eq!(written, ["(0.1 + 0.2)", "x", "2.0"]);
    let forms: Vec<&ArgumentForm> = call.arguments.iter().map(|a| &a.form).collect();
    assert_eq!(
        forms,
        [
            &ArgumentForm::Expression,
            &ArgumentForm::Name("x".into()),
            &ArgumentForm::Number(2.0)
        ]
    );
    let provided = found.provided.unwrap();
    assert_eq!(&source[provided.statement_span], "provide f");
}

#[test]
fn uses_of_a_name_skip_parameters_labels_and_inner_definitions() {
    let source = "size = 0.3;
grow = (size :: Num) => size * 2.0;
rec = (size: size, other: 1.0);
inner = (x :: Num) => (size = x; size + 1.0);
provide grow size - rec.size - inner size";
    let uses: Vec<usize> = uses_of(source, "size").iter().map(|s| s.start).collect();
    let lines: Vec<&str> = uses
        .iter()
        .map(|&at| source[..at].lines().last().unwrap_or(""))
        .collect();
    assert_eq!(uses.len(), 4, "{lines:?}");
}
