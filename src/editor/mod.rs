//! A program as the language server reads it: per given, definition and the result its checked
//! type, shown as people read types, and the findings in its statement; a function's parameters;
//! what the program provides and what each place is.

use crate::{
    host::Host,
    kernel::{
        Closure, Finding, FindingKind, Place, Program, Seen, Severity, Term, check, evaluate,
        lower_normal_form, nothing, num_type,
    },
    parse::{
        OutlineFunction, Parsed, Span, Supply, SyntaxError, core_environment, evaluate_seen,
        message, outline, parse_file_recovering, print_type,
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
    Value(Term),
    Type(Term),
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
        .map(|f| to_node_finding(f, &parsed, source))
        .collect();

    let mut nodes = Vec::new();
    let given_types = eval_given_types(&parsed);
    for (given, ty) in parsed.givens.iter().zip(&given_types) {
        nodes.push(EditorNode {
            key: format!("{GIVEN}{}", given.label.as_deref().unwrap_or("")),
            ty: shown(ty),
            inner: None,
            findings: Vec::new(),
        });
    }

    let all_types = definition_types(&parsed.program, &given_types);
    // The program defines the module of each `use` first, then the file's definitions.
    let def_types = all_types.get(outline.uses.len()..).unwrap_or_default();
    for (index, def) in outline.definitions.iter().enumerate() {
        let ty = def_types.get(index).map(shown).unwrap_or_default();
        let node_findings = take_findings(&mut all_findings, &def.statement_span);
        let inner = def
            .value
            .function
            .as_ref()
            .and_then(|func| inner_graph(func, def_types.get(index)));
        nodes.push(EditorNode {
            key: def.name.clone(),
            ty,
            inner,
            findings: node_findings,
        });
    }

    let result_span = outline
        .provided
        .as_ref()
        .map(|p| p.statement_span.clone())
        .unwrap_or(0..source.len());
    let result_findings = take_findings(&mut all_findings, &result_span);
    let result_ty = checked.value.as_ref().map(shown).unwrap_or_default();
    let (provided, previews) = previews(&parsed, checked.value.clone(), &types);
    nodes.push(EditorNode {
        key: RESULT.to_owned(),
        ty: result_ty,
        inner: None,
        findings: result_findings,
    });

    Some(EditorGraph {
        nodes,
        parameters: Vec::new(),
        errors,
        findings: all_findings,
        provided,
        previews,
    })
}

/// What the program provides and what each place of it is: a value from a run in which every
/// input is `!`, which is the value itself where no input is read, else the type the check
/// saw.
fn previews(
    parsed: &Parsed,
    type_of: Option<Term>,
    types: &Seen,
) -> (Option<Preview>, Vec<(Span, Preview)>) {
    let no_inputs = vec![nothing(); parsed.givens.len()];
    let (value, values) = match evaluate_seen(parsed, Supply::Values(&no_inputs)) {
        Ok((ran, values)) => (ran.value, values),
        Err(_) => (None, Seen::new()),
    };
    let (whole, known) = parsed.program.places_without_inputs();
    let provided = match whole {
        true => value.map(Preview::Value),
        false => type_of.map(Preview::Type),
    };
    let previews = (0..parsed.places.len())
        .filter_map(|index| {
            let place = Place(u32::try_from(index).ok()?);
            let value = known.contains(&place).then(|| values.get(&place)).flatten();
            let preview = match value {
                Some(value) => Preview::Value(value.clone()),
                None => Preview::Type(types.get(&place)?.clone()),
            };
            Some((parsed.span(place)?, preview))
        })
        .collect();
    (provided, previews)
}

fn inner_graph(func: &OutlineFunction, fn_type: Option<&Term>) -> Option<EditorGraph> {
    let mut parameters = Vec::new();
    let mut current = fn_type.cloned();
    for param in &func.parameters {
        let domain = current
            .as_ref()
            .and_then(|t| t.get::<Closure>())
            .and_then(|(c, ())| lower_normal_form(&c.domain));
        let shown_domain = domain.as_ref().map_or_else(|| "Any".to_owned(), shown);
        parameters.push((param.name.clone(), shown_domain));
        current = current
            .as_ref()
            .and_then(|t| t.get::<Closure>())
            .zip(domain)
            .and_then(|((c, ()), domain)| c.result_on(&domain).ok());
    }
    Some(EditorGraph {
        nodes: Vec::new(),
        parameters,
        errors: Vec::new(),
        findings: Vec::new(),
        provided: None,
        previews: Vec::new(),
    })
}

fn eval_given_types(parsed: &Parsed) -> Vec<Term> {
    parsed
        .givens
        .iter()
        .map(|g| evaluate(&g.type_of, &[]).unwrap_or_else(|_| num_type(1)))
        .collect()
}

/// Evaluates the checked type of each top-level `Program::Define` in order.
fn definition_types(program: &Program, given_types: &[Term]) -> Vec<Term> {
    let mut env = given_types.to_vec();
    let mut out = Vec::new();
    let mut current = program;
    while let Program::Define { value, body, .. } = current {
        let checked = check(value, &env);
        let ty = checked.type_of_result.unwrap_or_else(|| num_type(1));
        env.push(ty.clone());
        out.push(ty);
        current = body;
    }
    out
}

fn to_node_finding(finding: &Finding, parsed: &Parsed, source: &str) -> NodeFinding {
    let span = finding.place.and_then(|p| parsed.span(p));
    NodeFinding {
        severity: finding.severity(),
        kind: finding.kind.clone(),
        message: message(
            &finding.kind,
            finding.misfit.as_ref(),
            Some((source, parsed)),
        ),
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
fn shown(term: &Term) -> String {
    print_type(term)
}
