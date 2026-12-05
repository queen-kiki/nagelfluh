//! Errors and findings as text for a terminal, rendered with ariadne at their spans.

use ariadne::{Label, Report, ReportKind, Source};

use crate::kernel::{Finding, FindingKind, Misfit, Severity};

use super::{Parsed, Span, SyntaxError, print_cut, print_type};

/// The most characters of a term a message shows; a longer one is cut.
const MAX_SHOWN: usize = 80;

/// A finding in a few words, and what did not fit when it is told.
/// With `written`, the source and its program, a domain written in it is said as written.
pub fn message(
    kind: &FindingKind,
    misfit: Option<&Misfit>,
    written: Option<(&str, &Parsed)>,
) -> String {
    let words = words(kind);
    let Some(misfit) = misfit else {
        return words;
    };
    let left = match misfit.left_is_type {
        true => cut(&print_type(&misfit.left), MAX_SHOWN),
        false => print_cut(&misfit.left, MAX_SHOWN),
    };
    let as_written = written
        .zip(misfit.domain_written_at)
        .and_then(|((source, parsed), at)| {
            let span = parsed.span(at)?;
            let words: Vec<&str> = source.get(span)?.split_whitespace().collect();
            Some(cut(&words.join(" "), MAX_SHOWN))
        });
    let domain = as_written.or_else(|| misfit.domain.as_ref().map(|d| print_cut(d, MAX_SHOWN)));
    match domain {
        Some(domain) => format!("{words}: {left} does not fit {domain}"),
        None => format!("{words}: {left}"),
    }
}

/// `text` cut to `most` characters, marked with `…` when cut.
fn cut(text: &str, most: usize) -> String {
    match text.char_indices().nth(most) {
        Some((end, _)) => format!("{}…", &text[..end]),
        None => text.to_owned(),
    }
}

fn words(kind: &FindingKind) -> String {
    let fixed = match kind {
        FindingKind::NothingFits => "nothing fits",
        FindingKind::PartDropped => "part dropped",
        FindingKind::CannotTell => "fit not known",
        FindingKind::NotAFunction => "not a function",
        FindingKind::NoCut => "no cut fits",
        FindingKind::LabelMissing => "label missing",
        FindingKind::LabelMissingInSome => "label missing in some",
        FindingKind::PastTheEnd => "past the end",
        FindingKind::PastTheEndOfSome => "past the end of some",
        FindingKind::CannotCheck => "not checked here",
        FindingKind::MixedLevels => "numbers on more than one level",
        FindingKind::CountNotANumber => "count not a number",
        FindingKind::CountNotWhole => "count not a whole number of at least 0",
        FindingKind::TooManySteps { limit } => return format!("count above {limit}"),
        FindingKind::StepWidens => "state type not stable",
        FindingKind::WrongWidths { name, widths } => {
            let widths: Vec<String> = widths.iter().map(usize::to_string).collect();
            return format!("{name} takes no numbers of widths {}", widths.join(", "));
        }
        FindingKind::Stopped(error) => return error.to_string(),
    };
    fixed.to_owned()
}

/// Syntax errors of `source`.
pub fn render_errors(source: &str, errors: &[SyntaxError]) -> String {
    let reports = errors
        .iter()
        .map(|e| (ReportKind::Error, e.span(), e.to_string()));
    render(source, reports)
}

/// Findings of a run of `parsed`, parsed from `source`.
pub fn render_findings(source: &str, parsed: &Parsed, findings: &[Finding]) -> String {
    let reports = findings.iter().map(|finding| {
        let kind = match finding.severity() {
            Severity::Error => ReportKind::Error,
            Severity::Warning => ReportKind::Warning,
            Severity::Note => ReportKind::Advice,
        };
        let span = finding
            .place
            .and_then(|place| parsed.span(place))
            .unwrap_or(0..source.len());
        let text = message(
            &finding.kind,
            finding.misfit.as_ref(),
            Some((source, parsed)),
        );
        (kind, span, text)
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
