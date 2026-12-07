//! Warnings: what is written that does nothing or may not be what is meant, where nothing is
//! dropped. A definition of a name that already has definitions in scope joins them
//! (`scope.rs`); the join is judged on what the check saw of each value: a definition the
//! others already hold does nothing, a constant joined is one value more, and functions whose
//! argument types are the same or overlap answer together where they do. Argument types are
//! compared along the whole curried chain: two functions that take the same first argument and
//! different second ones do not overlap. A `use e.*` that leaves out labels some values of `e`
//! have says so (`resolve.rs`). Knows values and places; nothing of syntax.

use std::sync::Arc;

use nagelfluh_core::{
    program::{Place, Program},
    run::{Seen, run},
    value::Value,
};

use super::{Parsed, Span};

/// How deep the curried chains of two functions are followed.
const MAX_ARGUMENTS: usize = 8;

/// The kinds of warning. Closed set.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WarningKind {
    /// The definitions of a name take arguments of the same type.
    SameArgumentType,
    /// The definitions of a name take arguments of types that overlap.
    OverlappingArgumentTypes,
    /// A name with a constant among its definitions is defined again.
    ConstantDefinedAgain,
    /// A definition its name's other definitions already hold.
    DoesNothing,
    /// `use e.*` leaves out these labels, which some values of `e` have.
    UseLeavesOut(Vec<String>),
}

/// A warning and where it is.
#[derive(Debug, Clone, PartialEq)]
pub struct Warning {
    pub kind: WarningKind,
    pub span: Span,
}

impl Warning {
    /// The warning in words.
    pub fn message(&self) -> String {
        match &self.kind {
            WarningKind::SameArgumentType => {
                "multiple definitions with the same argument type".to_owned()
            }
            WarningKind::OverlappingArgumentTypes => {
                "multiple definitions with overlapping argument types".to_owned()
            }
            WarningKind::ConstantDefinedAgain => "multiple definitions of constant".to_owned(),
            WarningKind::DoesNothing => "additional declaration does nothing".to_owned(),
            WarningKind::UseLeavesOut(labels) => format!("use leaves out {}", labels.join(", ")),
        }
    }
}

/// A join of a definition with the definitions of its name before it: where the values are.
#[derive(Debug, Clone, PartialEq)]
pub struct Join {
    pub new: Place,
    pub earlier: Vec<Place>,
}

/// Every warning of `parsed`, its joins judged on `seen`, the values its check saw.
pub fn warnings(parsed: &Parsed, seen: &Seen) -> Vec<Warning> {
    let joins = parsed.scopes.joins().iter();
    let judged = joins.filter_map(|join| {
        let kind = judged(join, seen)?;
        let span = parsed.span(join.new)?;
        Some(Warning { kind, span })
    });
    parsed.warnings.iter().cloned().chain(judged).collect()
}

/// What is wrong with `join`, when anything is; nothing when a value was not seen.
fn judged(join: &Join, seen: &Seen) -> Option<WarningKind> {
    let new = seen.get(&join.new)?;
    let earlier: Vec<&Value> = join.earlier.iter().filter_map(|p| seen.get(p)).collect();
    if earlier.is_empty() {
        return None;
    }
    if earlier.iter().any(|value| holds(value, new)) {
        return Some(WarningKind::DoesNothing);
    }
    if !new.takes_arguments() || earlier.iter().any(|value| !value.takes_arguments()) {
        return Some(WarningKind::ConstantDefinedAgain);
    }
    let overlaps = earlier
        .iter()
        .map(|value| overlap(new, value, MAX_ARGUMENTS));
    overlaps.max().and_then(Overlap::warning)
}

/// Whether `value` already holds `new`: the same value, or data within it.
fn holds(value: &Value, new: &Value) -> bool {
    if value == new {
        return true;
    }
    match (value, new) {
        (Value::Data { data, .. }, Value::Data { data: inside, .. }) => {
            inside.within(data).unwrap_or(false)
        }
        _ => false,
    }
}

/// How the argument types of two functions meet, weakest first.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Overlap {
    Disjoint,
    Overlapping,
    Same,
}

impl Overlap {
    fn warning(self) -> Option<WarningKind> {
        match self {
            Overlap::Disjoint => None,
            Overlap::Overlapping => Some(WarningKind::OverlappingArgumentTypes),
            Overlap::Same => Some(WarningKind::SameArgumentType),
        }
    }
}

/// How the argument types of `f` and `g` meet along their curried chains, at most `depth`
/// arguments deep: disjoint when no argument, or no chain of them, is taken by both; the same
/// when every domain on the way is. What cannot be told is taken to overlap.
fn overlap(f: &Value, g: &Value, depth: usize) -> Overlap {
    let (Ok(from_f), Ok(from_g)) = (f.domain(), g.domain()) else {
        return Overlap::Overlapping;
    };
    let (Value::Data { data: of_f, .. }, Value::Data { data: of_g, .. }) = (&from_f, &from_g)
    else {
        return Overlap::Overlapping;
    };
    let Ok(both) = of_f.meet(of_g) else {
        return Overlap::Overlapping;
    };
    if both.holds_nothing().unwrap_or(false) {
        return Overlap::Disjoint;
    }
    let same = of_f.same(of_g).unwrap_or(false);
    let here = match same {
        true => Overlap::Same,
        false => Overlap::Overlapping,
    };
    let Ok(argument) = Value::within(both).bounded() else {
        return Overlap::Overlapping;
    };
    let results = (applied(f, &argument), applied(g, &argument));
    match results {
        (Some(after_f), Some(after_g))
            if depth > 1 && after_f.takes_arguments() && after_g.takes_arguments() =>
        {
            here.min(overlap(&after_f, &after_g, depth - 1))
        }
        _ => here,
    }
}

/// `function argument`, when the run ends.
fn applied(function: &Value, argument: &Value) -> Option<Value> {
    let call = Program::Apply {
        function: Arc::new(Program::Variable(0)),
        argument: Arc::new(Program::Variable(1)),
    };
    let ran = run(&call, &[argument.clone(), function.clone()]).ok()?;
    Some(ran.value)
}
