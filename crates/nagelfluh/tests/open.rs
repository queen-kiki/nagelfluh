//! `open t;`: every label of a record written out, or of a `given` of one, in scope as a name;
//! the errors when a label shadows a name or the labels are not written; the outline and the
//! uses of an opened label.

use nagelfluh::{
    host::Host,
    kernel::Identities,
    parse::{
        Supply, SyntaxError, core_environment, evaluate_parsed, outline, parse_file, print, uses_of,
    },
};

/// The value `source` provides on unknowns of its inputs, printed, or its errors.
fn provided(source: &str) -> Result<String, Vec<SyntaxError>> {
    let parsed = parse_file(source, &core_environment(), &Host::new())?;
    let ran = evaluate_parsed(&parsed, Supply::Unknowns(&mut Identities::new())).unwrap();
    Ok(ran.value.map_or("stopped".into(), |v| print(&v)))
}

#[test]
fn the_labels_of_a_given_are_names() {
    let opened = provided("open given (p: Num, t: Num);\nprovide p + t").unwrap();
    let read = provided("in = given (p: Num, t: Num);\nprovide in.p + in.t").unwrap();
    assert_eq!(opened, read);
    let parsed = parse_file(
        "open given (p: Num, t: Num);\nprovide p",
        &core_environment(),
        &Host::new(),
    )
    .unwrap();
    let labels: Vec<_> = parsed.givens.iter().map(|g| g.label.clone()).collect();
    assert_eq!(labels, [Some("p".into()), Some("t".into())]);
}

#[test]
fn the_labels_of_a_record_are_names_in_a_body() {
    let value = provided("f = x => (open (a: x, b: 2.0); a + b);\nprovide f 1.0").unwrap();
    assert_eq!(value, "3.0");
}

#[test]
fn a_label_that_shadows_a_name_is_an_error() {
    let errors = provided("p = 1.0;\nopen given (p: Num);\nprovide p").unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| matches!(e, SyntaxError::DefinedTwice { name, .. } if name == "p")),
        "{errors:?}"
    );
}

#[test]
fn labels_not_written_are_an_error_at_the_term() {
    let source = "r = (a: 1.0);\nopen r;\nprovide 1.0";
    let errors = provided(source).unwrap_err();
    let at = source.find("r;").unwrap();
    assert!(
        errors
            .iter()
            .any(|e| matches!(e, SyntaxError::Invalid { .. }) && e.span() == (at..at + 1)),
        "{errors:?}"
    );
}

#[test]
fn the_outline_has_a_definition_per_label_and_uses_reach_it() {
    let source = "open given (p: Num, t: Num);\nq = p * 2.0;\nprovide q + p";
    let outline = outline(source);
    let names: Vec<_> = outline
        .definitions
        .iter()
        .map(|d| (d.name.as_str(), d.opened))
        .collect();
    assert_eq!(names, [("p", true), ("t", true), ("q", false)]);
    let uses: Vec<&str> = uses_of(source, "p")
        .into_iter()
        .map(|span| &source[span])
        .collect();
    assert_eq!(uses, ["p", "p", "p"]);
    let label = uses_of(source, "p")[0].clone();
    assert_eq!(label.start, source.find("p:").unwrap());
}
