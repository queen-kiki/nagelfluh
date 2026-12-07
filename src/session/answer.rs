//! What a session says about a text it was asked about, a file or a file with a term at its end:
//! the text, its syntax errors, what its check found, its warnings, its type, and its value when
//! it was run; for a text that is shown, the type at each place, so that types are written with
//! the names in scope there. A text that does not parse or check is not run. Knows parsing and
//! running; nothing of a session's lines.

use nagelfluh_core::{
    data::Names,
    findings::Finding,
    run::{Seen, Stop},
    value::Value,
};

use crate::{
    host::Host,
    parse::{
        Environment, Parsed, Severity, Supply, SupplyError, SyntaxError, Warning, after_givens,
        check_seen_parsed_until, evaluate_until, parse_file_recovering, parse_session, severity,
        warnings,
    },
};

/// See the module comment. `parsed` is there when the text parsed far enough to be checked.
#[derive(Clone, Debug)]
pub struct Answer {
    pub source: String,
    pub parsed: Option<Parsed>,
    pub errors: Vec<SyntaxError>,
    pub findings: Vec<Finding>,
    pub type_of: Option<Value>,
    pub value: Option<Value>,
    /// The type at each place, when the text is shown.
    pub seen: Seen,
    /// What does nothing or may not be meant, when the text is shown.
    pub warnings: Vec<Warning>,
}

/// What is asked of a text. Closed: a check alone, a type to show, a value to show.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Asked {
    Checks,
    Type,
    Value,
}

impl Answer {
    /// Whether the text parsed and its check found no error.
    pub fn checks(&self) -> bool {
        let error = |finding: &Finding| severity(finding.kind) == Severity::Error;
        self.errors.is_empty() && !self.findings.iter().any(error) && self.type_of.is_some()
    }

    /// The names in scope where the text gives its result, to write its type with.
    pub fn names(&self) -> Names {
        let parsed = self.parsed.as_ref();
        parsed.map_or_else(Names::default, |parsed| parsed.result_names(&self.seen))
    }
}

/// Whether a source is a whole file, or a file with a term at its end (`parse_session`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Written {
    File,
    Session,
}

/// `source`, written as `written`, parsed with `host`, checked, and run when `asked` and the
/// check finds nothing. A file with givens is checked only.
pub fn answer(
    source: String,
    written: Written,
    environment: &Environment,
    host: &Host,
    asked: Asked,
    stop: &Stop,
) -> Result<Answer, SupplyError> {
    let (parsed, errors) = match written {
        Written::File => parse_file_recovering(&source, environment, host),
        Written::Session => parse_session(&source, environment, host),
    };
    let mut answer = Answer {
        source,
        parsed: None,
        errors,
        findings: Vec::new(),
        type_of: None,
        value: None,
        seen: Seen::new(),
        warnings: Vec::new(),
    };
    let Some(parsed) = parsed.filter(|_| answer.errors.is_empty()) else {
        return Ok(answer);
    };
    let checked = match asked {
        Asked::Checks => evaluate_until(&parsed, Supply::Types, stop)?,
        Asked::Type | Asked::Value => {
            let (checked, seen) = check_seen_parsed_until(&parsed, stop)?;
            answer.warnings = warnings(&parsed, &seen);
            answer.seen = seen;
            checked
        }
    };
    answer.findings = checked.findings;
    answer.type_of = match (written, parsed.givens.len()) {
        (Written::Session, givens) if givens > 0 => after_givens(&checked.value, givens),
        _ => Some(checked.value),
    };
    if asked == Asked::Value && answer.checks() && parsed.givens.is_empty() {
        answer.value = Some(evaluate_until(&parsed, Supply::Values(&[]), stop)?.value);
    }
    answer.parsed = Some(parsed);
    Ok(answer)
}
