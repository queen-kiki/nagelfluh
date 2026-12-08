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

const SOURCE: &str = "def Pick :: Univ@1 = lift (#a | #b);
given in :: (x: Pick);
def double :: Pick -> Pick -> (Pick, Pick) = (v :: Pick) => (w :: Pick) => (v, w);
def y :: Atom* = double in.x #b;
def bad :: Atom* = ((t :: lift #t) => t) #a;
def main :: Atom* = (y, #a);";

/// A syntax error in `c`, between definitions that parse.
const BROKEN: &str = "mod m;
def a :: Atom* = #one;
def b :: Atom* = (a, #two);
def c :: Atom* = (a, b;
def d :: Atom* = b.0;
def e :: Atom* = m.twice d;
def main :: Atom* = e;";

/// The module `BROKEN` loads.
fn module() -> Host {
    Host::new().with_source(
        "m",
        "def twice :: Atom* -> (Atom*, Atom*) = (x :: Atom*) => (x, x);",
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
    assert_eq!(keys, ["given in", "Pick", "double", "y", "bad", "main"]);
    assert_eq!(node(&graph, "given in").ty, "x: (#a@1 | #b@1)");
    assert_eq!(node(&graph, "y").ty, "(#a@1 | #b@1), #b@1");
    assert_eq!(node(&graph, "main").ty, "(#a@1 | #b@1), #b@1, #a@1");
}

#[test]
fn findings_sit_on_the_nodes_they_fall_in() {
    let graph = editor_graph(SOURCE, &Host::new()).unwrap();
    let kinds: Vec<FindingKind> = node(&graph, "bad")
        .findings
        .iter()
        .map(|f| f.kind)
        .collect();
    // `#a` is dropped, so `bad` is nothing, which is a finding of its own.
    assert_eq!(kinds, [FindingKind::ArgumentDropped, FindingKind::Nothing]);
    for key in ["given in", "Pick", "double", "y", "main"] {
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
    assert_eq!(parameters, [("v", "#a@1 | #b@1"), ("w", "#a@1 | #b@1")]);
    assert_eq!(
        node(&graph, "double").ty,
        "(#a@1 | #b@1) -> (#a@1 | #b@1) -> ((#a@1 | #b@1), (#a@1 | #b@1))"
    );
    assert!(node(&graph, "y").inner.is_none());
}

#[test]
fn what_reads_no_input_previews_as_its_value_and_the_rest_as_its_type() {
    let source = "def a :: Atom* = ((x :: Atom*) => x) #c;\ndef main :: Atom* = {a};";
    let graph = editor_graph(source, &Host::new()).unwrap();
    assert!(matches!(&graph.provided, Some(Preview::Value(v)) if print(v) == "{#c}"));
    let applied = graph
        .previews
        .iter()
        .find(|(span, _)| &source[span.clone()] == "((x :: Atom*) => x) #c");
    assert!(matches!(applied, Some((_, Preview::Value(v))) if print(v) == "#c"));
    // Without `bad`, which is nothing and so makes the whole file nothing.
    let clean = SOURCE.replace("def bad :: Atom* = ((t :: lift #t) => t) #a;\n", "");
    let graph = editor_graph(&clean, &Host::new()).unwrap();
    let Some(Preview::Type(provided)) = &graph.provided else {
        panic!("main reads an input");
    };
    assert_eq!(print_type(provided), "(#a@1 | #b@1), #b@1, #a@1");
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
        "def e :: Atom* = m.twice d;"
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
    assert_eq!(node(&graph, "e").ty, "#one@1, #one@1");
}

#[test]
fn a_line_that_is_no_definition_is_skipped() {
    let source =
        "def a :: Atom* = #one;\nthis is not one;\ndef b :: Atom* = a;\ndef main :: Atom* = b;";
    let found = outline(source);
    let names: Vec<&str> = found.definitions.iter().map(|d| d.name.as_str()).collect();
    assert_eq!(names, ["a", "b", "main"]);
    assert_eq!(found.errors.len(), 1);
    assert_eq!(uses_of(source, "a").len(), 2);
}

#[test]
fn the_outline_has_the_arguments_of_a_call_and_main() {
    let source = "def f :: Atom* = clamp (#low, #high) x #c;\ndef main :: Atom* = f;";
    let found = outline(source);
    let call = found.definitions[0].value.call.as_ref().unwrap();
    let written: Vec<&str> = call
        .arguments
        .iter()
        .map(|a| &source[a.span.clone()])
        .collect();
    assert_eq!(written, ["(#low, #high)", "x", "#c"]);
    let forms: Vec<&ArgumentForm> = call.arguments.iter().map(|a| &a.form).collect();
    assert_eq!(
        forms,
        [
            &ArgumentForm::Expression,
            &ArgumentForm::Name("x".into()),
            &ArgumentForm::Expression
        ]
    );
    let main = &found.definitions[1];
    assert_eq!(main.name, "main");
    assert_eq!(
        &source[main.statement_span.clone()],
        "def main :: Atom* = f;"
    );
}

/// A name is all its definitions in scope, so a parameter or an inner definition of the same
/// name does not hide the outer one: its uses there are uses of it too.
#[test]
fn uses_of_a_name_reach_through_parameters_and_skip_labels() {
    let source = "def size :: Atom@1 = #small;
def grow :: Atom@1 -> (Atom@1, Atom@1) = (size :: Atom@1) => (size, #two);
def rec :: Atom* = (size: size, other: #one);
def inner :: Atom@1 -> (Atom@1, Atom@1) = (x :: Atom@1) => (let size = x; (size, #one));
def main :: Atom* = (grow size, rec.size, inner size);";
    let uses: Vec<usize> = uses_of(source, "size").iter().map(|s| s.start).collect();
    let lines: Vec<&str> = uses
        .iter()
        .map(|&at| source[..at].lines().last().unwrap_or(""))
        .collect();
    assert_eq!(uses.len(), 6, "{lines:?}");
}
