//! Errors and findings as text for a terminal, rendered with ariadne at their spans. A finding
//! of the core is a drop [25]; this file says each in words.

use ariadne::{Label, Report, ReportKind, Source};
use nagelfluh_core::findings::{Finding, FindingKind, Misfit};

use super::{Parsed, Span, SyntaxError, print_cut, print_type};

/// The most characters of a value a message shows; a longer one is cut.
const MAX_SHOWN: usize = 80;

/// How much a finding matters to whoever reads it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Severity {
    /// Something is dropped: a type error.
    Error,
    /// Nothing is dropped, and the result is known less well than it could be.
    Warning,
}

/// A drop is an error; a fold that did not settle is a warning.
pub fn severity(kind: FindingKind) -> Severity {
    match kind {
        FindingKind::FoldNotSettled => Severity::Warning,
        FindingKind::ArgumentDropped
        | FindingKind::ResultDropped
        | FindingKind::DoesNotFit
        | FindingKind::NotAFunction
        | FindingKind::NotData
        | FindingKind::NoSuchBox
        | FindingKind::PastTheEnd => Severity::Error,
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

/// A finding in a few words, and what did not fit what when it is told.
pub fn message(kind: FindingKind, misfit: Option<&Misfit>, ran: Ran) -> String {
    let words = words(kind);
    let Some(misfit) = misfit else {
        return words.to_owned();
    };
    let (value, to) = match ran {
        Ran::OnValues => (
            print_cut(&misfit.value, MAX_SHOWN),
            cut(&print_type(&misfit.to.shifted(1)), MAX_SHOWN),
        ),
        Ran::OnTypes => (
            cut(&print_type(&misfit.value), MAX_SHOWN),
            cut(&print_type(&misfit.to), MAX_SHOWN),
        ),
    };
    format!("{words}: {value} does not fit {to}")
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
        FindingKind::NotAFunction => "not a function",
        FindingKind::NotData => "not data",
        FindingKind::NoSuchBox => "no such box",
        FindingKind::PastTheEnd => "past the end",
        FindingKind::FoldNotSettled => "fold not settled",
    }
}

/// Syntax errors of `source`.
pub fn render_errors(source: &str, errors: &[SyntaxError]) -> String {
    let reports = errors
        .iter()
        .map(|e| (ReportKind::Error, e.span(), e.to_string()));
    render(source, reports)
}

/// Findings of a run of `parsed`, parsed from `source`.
pub fn render_findings(source: &str, parsed: &Parsed, findings: &[Finding], ran: Ran) -> String {
    let reports = findings.iter().map(|finding| {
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
            message(finding.kind, finding.misfit.as_ref(), ran),
        )
    });
    render(source, reports)
}

fn render<'k>(
    source: &str,
    reports: impl Iterator<Item = (ReportKind<'k>, Span, String)>,
) -> String {
    let mut out = Vec::new();
    for (kind, span, text) in reports {
        let _ = Report::build(kind, span.clone())
            .with_message(&text)
            .with_label(Label::new(span).with_message(&text))
            .finish()
            .write(Source::from(source), &mut out);
    }
    String::from_utf8_lossy(&out).into_owned()
}
