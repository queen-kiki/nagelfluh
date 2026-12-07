//! End to end on one program, `tests/benchmarks/traffic.nf`: its evaluation, and what the
//! language server says of it.

use nagelfluh::{
    host::Host,
    language::Document,
    parse::{Supply, core_environment, evaluate_parsed, main_of, parse_file, print, record},
};
use nagelfluh_core::{
    data::{Data, Leaf, Token},
    value::Value,
};

const SOURCE: &str = include_str!("benchmarks/traffic.nf");

/// The name `#name` on level 0, as a value.
fn name(name: &str) -> Value {
    Value::known(Data::leaf(&Leaf::new(Token::name(name), 0)))
}

#[test]
fn traffic_evaluates_and_checks() {
    let host = Host::new().with_std();
    let parsed = parse_file(SOURCE, &core_environment(), &host).expect("traffic.nf parses");

    // Type-check: no findings.
    let checked = evaluate_parsed(&parsed, Supply::Types).expect("type-check succeeds");
    assert!(
        checked.findings.is_empty(),
        "unexpected findings: {:?}",
        checked.findings
    );

    // Evaluate on concrete inputs, the one given `in`: light = #red, cars = #few.
    let given = record::record(&[("light".into(), name("red")), ("cars".into(), name("few"))])
        .expect("the given is a record");
    let ran = evaluate_parsed(&parsed, Supply::Values(&[given])).expect("evaluation succeeds");
    assert!(
        ran.findings.is_empty(),
        "unexpected runtime findings: {:?}",
        ran.findings
    );
    let main = main_of(&ran.value).expect("the file has a main");
    assert_eq!(
        print(&main),
        "light: #red, queue: (#few, #walk), later: #amber, tag: #ok, lifted: #ok@1"
    );
}

#[test]
fn lsp_analyses_traffic_cleanly() {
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
    for expected in ["apply_cmd", "swap_pair", "apply_twice", "step", "final"] {
        assert!(
            names.contains(&expected),
            "missing symbol {expected} in {names:?}"
        );
    }

    // Hover on a definition: its value where it reads no input, else its type.
    let offset_pos = SOURCE.find("def later ::").expect("later definition") + "def ".len();
    let hover = doc.hover(offset_pos + 1).expect("hover on later");
    assert_eq!(hover.text, "later = #amber");
    let swapped_pos = SOURCE.find("def swapped ::").expect("swapped definition") + "def ".len();
    let hover = doc.hover(swapped_pos + 1).expect("hover on swapped");
    assert!(hover.text.contains("#few@1"), "{:?}", hover.text);

    let final_pos = SOURCE.find("def final ::").expect("final definition") + "def ".len();
    let final_hover = doc.hover(final_pos + 1).expect("hover on final");
    assert!(
        final_hover.text.contains("light:") && final_hover.text.contains("queue:"),
        "expected record hover for final, got {:?}",
        final_hover.text
    );

    // Go-to-definition from a use of `step` jumps back to the name of its definition.
    let step_use = SOURCE.find("step after_wait").expect("step use");
    let step_def = SOURCE.find("step ::").expect("step def");
    let targets = doc.definitions(step_use + 1);
    assert_eq!(targets.len(), 1, "{targets:?}");
    assert_eq!(targets[0].start, step_def);

    // Completions and semantic highlights are populated.
    assert!(!doc.completions(offset_pos).is_empty());
    assert!(!doc.tokens().is_empty());
}
