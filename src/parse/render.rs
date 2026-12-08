//! Errors and findings as text for a terminal, rendered with ariadne at their spans. A finding
//! of the core is a drop [25] or a value that may be nothing; this file says each in words.

use ariadne::{Label, Report, ReportKind, Source};
use nagelfluh_core::{
    data::Names,
    findings::{Finding, FindingKind, Misfit},
    run::Seen,
};

use super::{Parsed, Span, SyntaxError, Warning, print_cut_with, print_type_with};

/// The most characters of a value a message shows; a longer one is cut.
const MAX_SHOWN: usize = 80;

/// How much a finding matters to whoever reads it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Severity {
    /// Something is dropped, or may be nothing: a type error.
    Error,
    /// Nothing is dropped, but what is written does nothing or may not be what is meant.
    Warning,
}

/// A drop is an error; what does nothing is a warning.
pub fn severity(kind: FindingKind) -> Severity {
    match kind {
        FindingKind::ArgumentDropped
        | FindingKind::ResultDropped
        | FindingKind::DoesNotFit
        | FindingKind::NotData
        | FindingKind::NoSuchBox
        | FindingKind::Nothing
        | FindingKind::PastTheEnd => Severity::Error,
        FindingKind::AppliesConstant => Severity::Warning,
    }
}

/// How the run that found something was made.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ran {
    /// On values: what did not fit is a value, and what it met is on its level.
    OnValues,
    /// On types, one level up: both are types.
    OnTypes,
}

/// What did not fit what, else the finding in a few words.
pub fn message(kind: FindingKind, misfit: Option<&Misfit>, ran: Ran) -> String {
    message_with(kind, misfit, ran, &Names::default())
}

/// `message`, its types written with `names` (`print_type_with`).
pub fn message_with(kind: FindingKind, misfit: Option<&Misfit>, ran: Ran, names: &Names) -> String {
    let said = |misfit| misfit_text(misfit, ran, names);
    misfit.map_or_else(|| words(kind).to_owned(), said)
}

/// `value does not fit type`, each cut to `MAX_SHOWN`.
fn misfit_text(misfit: &Misfit, ran: Ran, names: &Names) -> String {
    let (value, to) = match ran {
        Ran::OnValues => (
            print_cut_with(&misfit.value, MAX_SHOWN, names),
            cut(&print_type_with(&misfit.to.shifted(1), names), MAX_SHOWN),
        ),
        Ran::OnTypes => (
            cut(&print_type_with(&misfit.value, names), MAX_SHOWN),
            cut(&print_type_with(&misfit.to, names), MAX_SHOWN),
        ),
    };
    format!("{value} does not fit {to}")
}

/// `text` cut to `most` characters, marked with `…` when cut.
fn cut(text: &str, most: usize) -> String {
    match text.char_indices().nth(most) {
        Some((end, _)) => format!("{}…", &text[..end]),
        None => text.to_owned(),
    }
}

fn words(kind: FindingKind) -> &'static str {
    match kind {
        FindingKind::ArgumentDropped => "argument dropped",
        FindingKind::ResultDropped => "result dropped",
        FindingKind::DoesNotFit => "does not fit",
        FindingKind::AppliesConstant => "applies a constant",
        FindingKind::NotData => "not data",
        FindingKind::NoSuchBox => "no such box",
        FindingKind::PastTheEnd => "past the end",
        FindingKind::Nothing => "may be nothing",
    }
}

/// Syntax errors of `source`, written in what is called `name`.
pub fn render_errors(name: &str, source: &str, errors: &[SyntaxError]) -> String {
    let reports = errors
        .iter()
        .map(|e| (ReportKind::Error, e.span(), e.to_string(), related(e)));
    render(name, source, reports)
}

/// Findings of a run of `parsed`, parsed from `source`, written in what is called `name`.
pub fn render_findings(
    name: &str,
    source: &str,
    parsed: &Parsed,
    findings: &[Finding],
    ran: Ran,
) -> String {
    render_findings_with(name, source, parsed, findings, ran, None)
}

/// `render_findings`, each finding's types written with the names in scope at its place, as
/// `seen`, the places of a check of `parsed`, says they are.
pub fn render_findings_with(
    name: &str,
    source: &str,
    parsed: &Parsed,
    findings: &[Finding],
    ran: Ran,
    seen: Option<&Seen>,
) -> String {
    let reports = findings.iter().map(|finding| {
        let names = seen.map_or_else(Names::default, |seen| parsed.names_at(finding.place, seen));
        let kind = match severity(finding.kind) {
            Severity::Error => ReportKind::Error,
            Severity::Warning => ReportKind::Warning,
        };
        let span = finding
            .place
            .and_then(|place| parsed.span(place))
            .unwrap_or(0..source.len());
        (
            kind,
            span,
            message_with(finding.kind, finding.misfit.as_ref(), ran, &names),
            Vec::new(),
        )
    });
    render(name, source, reports)
}

/// `warnings` of a program parsed from `source`, each where it is, written in what is called
/// `name`.
pub fn render_warnings(name: &str, source: &str, warnings: &[Warning]) -> String {
    let reports = warnings.iter().map(|warning| {
        let span = warning.span.clone();
        (ReportKind::Warning, span, warning.message(), Vec::new())
    });
    render(name, source, reports)
}

/// What an error points at besides where it is, with what it says there: the bracket left
/// open.
pub fn related(error: &SyntaxError) -> Vec<(Span, &'static str)> {
    match error {
        SyntaxError::Unexpected {
            open: Some(open), ..
        } => {
            let said = match open.by_indentation {
                false => "not closed",
                true => "seems not closed",
            };
            vec![(open.span.clone(), said)]
        }
        _ => Vec::new(),
    }
}

/// Each report: what kind, where, what it says, and what else it points at.
fn render<'k>(
    name: &str,
    source: &str,
    reports: impl Iterator<Item = (ReportKind<'k>, Span, String, Vec<(Span, &'static str)>)>,
) -> String {
    let mut out = Vec::new();
    for (kind, span, text, also) in reports {
        // In the order they are written: ariadne starts the source again at a label on an
        // earlier line than the one before it.
        let mut labels: Vec<(Span, &str)> = also;
        labels.push((span.clone(), &text));
        labels.sort_by_key(|(at, _)| at.start);
        let labels = labels
            .into_iter()
            .map(|(at, said)| Label::new((name, at)).with_message(said));
        let _ = Report::build(kind, (name, span))
            .with_message(&text)
            .with_labels(labels)
            .finish()
            .write((name, Source::from(source)), &mut out);
    }
    String::from_utf8_lossy(&out).into_owned()
}
