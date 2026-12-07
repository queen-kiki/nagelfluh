//! What a session says about a text it was asked about: the text, its syntax errors, what its
//! check found, its type, and its value when it was run; for a text that is shown, the type at
//! each place, so that types are written with the names in scope there. A text that does not
//! parse or check is not run. Knows parsing and running; nothing of a session's lines.

use nagelfluh_core::{
    data::Names,
    findings::Finding,
    run::{Seen, Stop},
    value::Value,
};

use crate::{
    host::Host,
    parse::{
        Environment, Parsed, Supply, SupplyError, SyntaxError, check_seen_parsed_until,
        evaluate_until, parse_file_recovering, parse_term_hosted,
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
}

/// What is asked of a text. Closed: a check alone, a type to show, a value to show.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Asked {
    Checks,
    Type,
    Value,
}

impl Answer {
    /// Whether the text parsed and its check found nothing.
    pub fn checks(&self) -> bool {
        self.errors.is_empty() && self.findings.is_empty() && self.type_of.is_some()
    }

    /// The names in scope where the text gives its result, to write its type with.
    pub fn names(&self) -> Names {
        let parsed = self.parsed.as_ref();
        parsed.map_or_else(Names::default, |parsed| parsed.result_names(&self.seen))
    }
}

/// Whether a source is a whole file or the session's term.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Written {
    File,
    Term,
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
        Written::Term => parse_term_hosted(&source, environment, host),
    };
    let mut answer = Answer {
        source,
        parsed: None,
        errors,
        findings: Vec::new(),
        type_of: None,
        value: None,
        seen: Seen::new(),
    };
    let Some(parsed) = parsed.filter(|_| answer.errors.is_empty()) else {
        return Ok(answer);
    };
    let checked = match asked {
        Asked::Checks => evaluate_until(&parsed, Supply::Types, stop)?,
        Asked::Type | Asked::Value => {
            let (checked, seen) = check_seen_parsed_until(&parsed, stop)?;
            answer.seen = seen;
            checked
        }
    };
    answer.findings = checked.findings;
    answer.type_of = Some(checked.value);
    if asked == Asked::Value && answer.findings.is_empty() && parsed.givens.is_empty() {
        answer.value = Some(evaluate_until(&parsed, Supply::Values(&[]), stop)?.value);
    }
    answer.parsed = Some(parsed);
    Ok(answer)
}
