//! A program as the language server reads it: per given, definition and the result its checked
//! type, shown as people read types, and the findings in its statement; a function's parameters;
//! what the program provides and what each place is.

use nagelfluh_core::{
    findings::{Finding, FindingKind},
    program::Program,
    run::Seen,
    value::Value,
};

use crate::{
    host::Host,
    parse::{
        OutlineFunction, Parsed, Ran, Severity, Span, Supply, SyntaxError, core_environment,
        evaluate_seen, message_with, outline, parse_file_recovering, print_type, result_type,
        severity,
    },
};

/// The key of the provided result, and of a function's.
pub const RESULT: &str = "result";
/// The keys of input nodes start so: `given p`.
pub const GIVEN: &str = "given ";

#[derive(Clone, Debug, Default)]
pub struct EditorGraph {
    pub nodes: Vec<EditorNode>,
    pub parameters: Vec<(String, String)>,
    pub errors: Vec<SyntaxError>,
    pub findings: Vec<NodeFinding>,
    /// What the file provides.
    pub provided: Option<Preview>,
    /// What each place of the file is, where it was reached.
    pub previews: Vec<(Span, Preview)>,
}

/// What an expression is, at the lowest level where it is fully known: its value where it
/// depends on no input and no parameter of a function around it, else its type.
#[derive(Clone, Debug)]
pub enum Preview {
    Value(Value),
    Type(Value),
}

impl Preview {
    /// What a check saw, one level up: a value where the check knows it exactly, which is
    /// then the lift of the value [26.1]; else a type.
    fn of(seen: &Value) -> Preview {
        match seen.is_known() {
            true => Preview::Value(seen.shifted(-1)),
            false => Preview::Type(seen.clone()),
        }
    }
}

#[derive(Clone, Debug)]
pub struct EditorNode {
    pub key: String,
    pub ty: String,
    pub inner: Option<EditorGraph>,
    pub findings: Vec<NodeFinding>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct NodeFinding {
    pub kind: FindingKind,
    /// The finding in words, what did not fit said in the program's words where it can be.
    pub message: String,
    pub severity: Severity,
    pub span: Option<Span>,
}

/// Builds the checked graph of `source` against `host`.
pub fn editor_graph(source: &str, host: &Host) -> Option<EditorGraph> {
    let environment = core_environment();
    let (parsed, errors) = parse_file_recovering(source, &environment, host);
    let parsed = parsed?;
    let (checked, types) = evaluate_seen(&parsed, Supply::Types).ok()?;
    let outline = outline(source);
    let mut all_findings: Vec<NodeFinding> = checked
        .findings
        .iter()
        .map(|f| to_node_finding(f, &parsed, &types))
        .collect();

    let mut nodes = Vec::new();
    for given in &parsed.givens {
        nodes.push(EditorNode {
            key: format!("{GIVEN}{}", given.label),
            ty: shown(&given.type_of),
            inner: None,
            findings: Vec::new(),
        });
    }

    let all_types = definition_types(parsed.body(), &types);
    // The program defines the module of each `use` first, then the file's definitions.
    let def_types = all_types.get(outline.uses.len()..).unwrap_or_default();
    for (index, def) in outline.definitions.iter().enumerate() {
        let type_of = def_types.get(index).and_then(Option::as_ref);
        let node_findings = take_findings(&mut all_findings, &def.statement_span);
        let function = def.value.function.as_ref();
        nodes.push(EditorNode {
            key: def.name.clone(),
            ty: type_of.map(shown).unwrap_or_default(),
            inner: function.map(|function| inner_graph(function, type_of)),
            findings: node_findings,
        });
    }

    let result_span = outline
        .provided
        .as_ref()
        .map(|p| p.statement_span.clone())
        .unwrap_or(0..source.len());
    let result_findings = take_findings(&mut all_findings, &result_span);
    nodes.push(EditorNode {
        key: RESULT.to_owned(),
        ty: shown(&checked.value),
        inner: None,
        findings: result_findings,
    });

    Some(EditorGraph {
        nodes,
        parameters: Vec::new(),
        errors,
        findings: all_findings,
        provided: Some(Preview::of(&checked.value)),
        previews: previews(&parsed, &types),
    })
}

/// What each place of the program is, where the check reached it.
fn previews(parsed: &Parsed, types: &Seen) -> Vec<(Span, Preview)> {
    let seen = types.iter();
    seen.filter_map(|(place, value)| Some((parsed.span(*place)?, Preview::of(value))))
        .collect()
}

/// The parameters of a function written as `func`, each with the type it takes, read off the
/// function's checked type.
fn inner_graph(func: &OutlineFunction, fn_type: Option<&Value>) -> EditorGraph {
    let mut parameters = Vec::new();
    let mut current = fn_type.cloned();
    for param in &func.parameters {
        let function = current.map(|value| value.sure().clone());
        let function = function.filter(Value::is_function);
        let domain = function
            .as_ref()
            .and_then(|function| function.domain().ok());
        let domain = domain.map(|domain| shown(&domain));
        parameters.push((
            param.name.clone(),
            domain.unwrap_or_else(|| "Any".to_owned()),
        ));
        current = function.as_ref().and_then(result_type);
    }
    EditorGraph {
        parameters,
        ..EditorGraph::default()
    }
}

/// The checked type of each top-level definition, in order: what the check saw at the place
/// of its value. `None` for one the check did not reach.
fn definition_types(program: &Program, types: &Seen) -> Vec<Option<Value>> {
    let mut out = Vec::new();
    let mut current = program;
    while let Program::Define { value, body, .. } = current {
        out.push(match value.as_ref() {
            Program::At(place, _) => types.get(&place.0).cloned(),
            _ => None,
        });
        current = body;
    }
    out
}

/// A finding where it is, its types written with the names in scope there.
fn to_node_finding(finding: &Finding, parsed: &Parsed, types: &Seen) -> NodeFinding {
    let span = finding.place.and_then(|p| parsed.span(p));
    let names = parsed.names_at(finding.place, types);
    NodeFinding {
        severity: severity(finding.kind),
        kind: finding.kind,
        message: message_with(finding.kind, finding.misfit.as_ref(), Ran::OnTypes, &names),
        span,
    }
}

fn take_findings(findings: &mut Vec<NodeFinding>, span: &Span) -> Vec<NodeFinding> {
    let mut inside = Vec::new();
    findings.retain(|f| {
        if let Some(fspan) = &f.span
            && fspan.start >= span.start
            && fspan.end <= span.end
        {
            inside.push(f.clone());
            false
        } else {
            true
        }
    });
    inside
}

/// A checked type, as people read one.
fn shown(type_of: &Value) -> String {
    print_type(type_of)
}
