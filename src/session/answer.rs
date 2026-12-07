//! What a session says about a text it was asked about: the text, its syntax errors, what its
//! check found, its type, and its value when it was run. A text that does not parse or check
//! is not run. Knows parsing and running; nothing of a session's lines.

use nagelfluh_core::{findings::Finding, run::Stop, value::Value};

use crate::{
    host::Host,
    parse::{
        Environment, Parsed, Supply, SupplyError, SyntaxError, evaluate_until,
        parse_file_recovering,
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
}

/// Whether to run the text after its check.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Asked {
    Type,
    Value,
}

impl Answer {
    /// Whether the text parsed and its check found nothing.
    pub fn checks(&self) -> bool {
        self.errors.is_empty() && self.findings.is_empty() && self.type_of.is_some()
    }
}

/// `source`, a whole file, parsed with `host`, checked, and run when `asked` and the check finds
/// nothing. A file with givens is checked only.
pub fn answer(
    source: String,
    environment: &Environment,
    host: &Host,
    asked: Asked,
    stop: &Stop,
) -> Result<Answer, SupplyError> {
    let (parsed, errors) = parse_file_recovering(&source, environment, host);
    let mut answer = Answer {
        source,
        parsed: None,
        errors,
        findings: Vec::new(),
        type_of: None,
        value: None,
    };
    let Some(parsed) = parsed.filter(|_| answer.errors.is_empty()) else {
        return Ok(answer);
    };
    let checked = evaluate_until(&parsed, Supply::Types, stop)?;
    answer.findings = checked.findings;
    answer.type_of = Some(checked.value);
    if asked == Asked::Value && answer.findings.is_empty() && parsed.givens.is_empty() {
        answer.value = Some(evaluate_until(&parsed, Supply::Values(&[]), stop)?.value);
    }
    answer.parsed = Some(parsed);
    Ok(answer)
}
