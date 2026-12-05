//! End to end on one program, `tests/benchmarks/kinematics.nf`: its evaluation, and what the
//! language server says of it.

use nagelfluh::{
    host::Host,
    kernel::{Literal, Number, get, named, number, same},
    language::Document,
    parse::{Supply, core_environment, evaluate_parsed, parse_file},
};

const SOURCE: &str = include_str!("benchmarks/kinematics.nf");

fn number_value(term: &nagelfluh::kernel::Term) -> f64 {
    let (lit, ()) = term
        .get::<Literal<Number>>()
        .unwrap_or_else(|| panic!("expected number literal, got {term}"));
    lit.value.0
}

#[test]
fn kinematics_evaluates_and_checks() {
    let host = Host::new().with_std();
    let parsed = parse_file(SOURCE, &core_environment(), &host).expect("kinematics.nf parses");

    // Type-check: no findings.
    let checked = evaluate_parsed(&parsed, Supply::Types).expect("type-check succeeds");
    assert!(
        checked.findings.is_empty(),
        "unexpected findings: {:?}",
        checked.findings
    );

    // Evaluate on concrete inputs: pos = 1.5, vel = 2.0.
    let ran = evaluate_parsed(&parsed, Supply::Values(&[number(1.5, 0), number(2.0, 0)]))
        .expect("evaluation succeeds");
    assert!(
        ran.findings.is_empty(),
        "unexpected runtime findings: {:?}",
        ran.findings
    );
    let value = ran.value.expect("value produced");

    let x = get(&value, "x").unwrap();
    let v = get(&value, "v").unwrap();
    let tag = get(&value, "tag").unwrap();
    let lifted = get(&value, "lifted").unwrap();

    assert_eq!(number_value(&x), 14.875);
    assert_eq!(number_value(&v), 2.0625);
    assert!(same(&tag, &named("ok", 0)), "tag was {tag}");
    assert!(same(&lifted, &named("ok", 1)), "lifted was {lifted}");
}

#[test]
fn lsp_analyses_kinematics_cleanly() {
    let doc = Document::new(SOURCE);

    // No diagnostics.
    assert!(
        doc.diagnostics().is_empty(),
        "unexpected LSP diagnostics: {:?}",
        doc.diagnostics()
    );

    // Document symbols cover key definitions.
    let symbols = doc.symbols();
    let names: Vec<&str> = symbols.iter().map(|s| s.name.as_str()).collect();
    for expected in ["apply_cmd", "scale_pair", "apply_twice", "step", "final"] {
        assert!(
            names.contains(&expected),
            "missing symbol {expected} in {names:?}"
        );
    }

    // Hover on a definition: its value where it reads no input, else its type.
    let offset_pos = SOURCE.find("offset =").expect("offset definition");
    let hover = doc.hover(offset_pos + 1).expect("hover on offset");
    assert_eq!(hover.text, "offset = 2");
    let scaled_pos = SOURCE.find("scaled =").expect("scaled definition");
    let hover = doc.hover(scaled_pos + 1).expect("hover on scaled");
    assert!(hover.text.contains("Num"), "{:?}", hover.text);

    let final_pos = SOURCE.find("final =").expect("final definition");
    let final_hover = doc.hover(final_pos + 1).expect("hover on final");
    assert!(
        final_hover.text.contains("x:") && final_hover.text.contains("v:"),
        "expected record hover for final, got {:?}",
        final_hover.text
    );

    // Go-to-definition from a use of `step` jumps back to `step =`.
    let step_use = SOURCE.find("step after_coast").expect("step use");
    let step_def = SOURCE.find("step =").expect("step def");
    let target = doc.definition(step_use + 1).expect("definition of step");
    assert_eq!(target.start, step_def);

    // Completions and semantic highlights are populated.
    assert!(!doc.completions(offset_pos).is_empty());
    assert!(!doc.tokens().is_empty());
}
