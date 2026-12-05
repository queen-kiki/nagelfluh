//! Holes: `_` is an input not connected yet. A program with holes is checked, each hole noted
//! with the type expected of it at its place, and not lowered.

use nagelfluh::{
    host::Host,
    kernel::{FindingKind, Severity},
    modules::scene,
    parse::{Supply, core_environment, evaluate_parsed, parse_file},
    scene::{CompileError, compile, sources_of},
};

const INPUTS: &str =
    "use math;\nin = given (p: (Num, Num, Num), t: Num);\nlength = math.length;\nsin = math.sin;\n";

/// The notes of the check of `body`: the text each is at and the type it expects.
fn expected(body: &str) -> Vec<(String, String)> {
    let source = format!("{INPUTS}{body}");
    let parsed = parse_file(&source, &core_environment(), &host()).unwrap();
    let checked = evaluate_parsed(&parsed, Supply::Types).unwrap();
    checked
        .findings
        .iter()
        .filter_map(|f| match &f.kind {
            FindingKind::HoleExpects { expected } => {
                assert_eq!(f.severity(), Severity::Note);
                let span = parsed.span(f.place?)?;
                Some((source[span].to_owned(), expected.to_string()))
            }
            _ => None,
        })
        .collect()
}

#[test]
fn a_hole_passed_to_a_function_expects_its_domain() {
    // Checked on, the hole is then the type expected of it: `mul` inside `f` gets `Num`.
    let found = expected("f = (x :: Num) => x * 2.0; provide f _");
    assert_eq!(found, [("_".to_owned(), "Num".to_owned())]);
}

#[test]
fn a_program_with_two_holes_reports_both_and_does_not_compile() {
    let body = "f = (q :: (Num, Num, Num)) => length q; provide f _ - _";
    let source = format!("{INPUTS}{body}");
    let error = compile(&source, &sources_of(&scene::module()), &host()).unwrap_err();
    let CompileError::Open { holes, .. } = error else {
        panic!("{error}");
    };
    let at: Vec<&str> = holes.iter().map(|h| &source[h.span.clone()]).collect();
    assert_eq!(at, ["_", "_"]);
    assert_ne!(holes[0].span, holes[1].span);
    assert_eq!(holes[0].expected, ["Num, Num, Num"]);
    assert_eq!(holes[1].expected, ["Num*"]);
}

#[test]
fn a_builtin_on_a_hole_is_a_number() {
    let source = format!("{INPUTS}provide sin _ + 1.0");
    let parsed = parse_file(&source, &core_environment(), &host()).unwrap();
    let checked = evaluate_parsed(&parsed, Supply::Types).unwrap();
    assert_eq!(checked.value.map(|t| t.to_string()).as_deref(), Some("Num"));
}

/// No modules.
fn host() -> Host {
    Host::new().with_std()
}
