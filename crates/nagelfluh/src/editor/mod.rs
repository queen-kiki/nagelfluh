//! Checked type & diagnostic projection of a nagelfluh program for the language server.

use crate::{
    host::Host,
    kernel::{
        BaseType, Boxed, Closure, Finding, FindingKind, Literal, Number, Place, Program, Seen,
        Severity, Term, alternatives, check, evaluate, nothing, num_type, sum, tuple,
    },
    parse::{
        OutlineFunction, Parsed, Span, Supply, SyntaxError, core_environment, evaluate_seen,
        message, outline, parse_file_recovering, print,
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
    pub inputs: Vec<InputRow>,
    pub inner: Option<EditorGraph>,
    pub findings: Vec<NodeFinding>,
}

#[derive(Clone, Debug)]
pub struct InputRow {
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
            inputs: Vec::new(),
            inner: None,
            findings: Vec::new(),
        });
    }

    let def_types = definition_types(&parsed.program, &given_types);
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
            inputs: Vec::new(),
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
        inputs: Vec::new(),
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
            .map(|(c, ())| shown(&c.domain))
            .unwrap_or_else(|| "Any".to_owned());
        parameters.push((param.name.clone(), domain));
        current = current
            .as_ref()
            .and_then(|t| t.get::<Closure>())
            .and_then(|(c, ())| c.result_on(&c.domain).ok());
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

/// Prints a checked type with number literals shown as `Num`.
fn shown(term: &Term) -> String {
    let widened = widen_literals(term).unwrap_or_else(|| term.clone());
    print(&widened)
}

fn widen_literals(term: &Term) -> Option<Term> {
    let words: Vec<Term> = alternatives(term)
        .iter()
        .map(|w| {
            let atoms: Vec<Term> = w.iter().map(widen_atom).collect();
            tuple(&atoms).ok()
        })
        .collect::<Option<Vec<_>>>()?;
    sum(&words).ok()
}

fn widen_atom(atom: &Term) -> Term {
    if let Some((lit, ())) = atom.get::<Literal<Number>>() {
        return BaseType::<Number>::level_term(lit.level);
    }
    if let Some((Boxed, inside)) = atom.get::<Boxed>() {
        return Term::new(Boxed, inside.iter().map(widen_atom).collect());
    }
    atom.clone()
}

trait LevelTerm {
    fn level_term(level: u32) -> Term;
}

impl LevelTerm for BaseType<Number> {
    fn level_term(level: u32) -> Term {
        num_type(level)
    }
}
