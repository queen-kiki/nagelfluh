//! Errors and findings as text for a terminal, rendered with ariadne at their spans. The one
//! place that turns them into text; nothing else here prints.

use ariadne::{Label, Report, ReportKind, Source};

use crate::kernel::{Finding, FindingKind, Severity};

use super::{Parsed, Span, SyntaxError};

/// A finding in a few words.
pub fn message(kind: &FindingKind) -> String {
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
        FindingKind::LabelOverLevels => "label over more than one level",
        FindingKind::CannotCheck => "not checked here",
        FindingKind::MixedLevels => "numbers on more than one level",
        FindingKind::CountNotANumber => "count not a number",
        FindingKind::CountNotWhole => "count not a whole number of at least 0",
        FindingKind::TooManySteps { limit } => return format!("count above {limit}"),
        FindingKind::StepWidens => "state type not stable",
        FindingKind::LoopStateNotNumbers => "loop state not made of numbers",
        FindingKind::LoopShapeChanges => "step changes the shape of the state",
        FindingKind::ParameterNotKnown => "parameter depends on an input",
        FindingKind::NotOneNumber => "not one number",
        FindingKind::HoleExpects { expected } => return format!("expects {expected}"),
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

/// Findings of a run of `parsed`, parsed from `source`. A finding without a place is at the
/// whole source.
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
        (kind, span, message(&finding.kind))
    });
    render(source, reports)
}

fn render<'k>(
    source: &str,
    reports: impl Iterator<Item = (ReportKind<'k>, Span, String)>,
) -> String {
    let mut out = Vec::new();
    for (kind, span, text) in reports {
        // Writing into a Vec cannot fail.
        let _ = Report::build(kind, span.clone())
            .with_message(&text)
            .with_label(Label::new(span).with_message(&text))
            .finish()
            .write(Source::from(source), &mut out);
    }
    String::from_utf8_lossy(&out).into_owned()
}
