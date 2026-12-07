//! The names in scope at each place of a program, and where each definition's value is, so
//! that what is printed for a place can be written with the names visible there. Entries form
//! chains, innermost first; a parameter is an entry without a value, which hides an outer name
//! of its own. A name's value is what a check saw at its value's place, one level down to sit
//! with the types it is compared to; a record also names its fields, `name.field`. Knows
//! programs' places and values; nothing of syntax.

use nagelfluh_core::{
    data::{Data, Names},
    program::Place,
    run::Seen,
    value::Value,
};

use super::record;

/// See the module comment.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Scopes {
    entries: Vec<Entry>,
    /// The innermost entry in scope at each place, by the place's number.
    at: Vec<Option<usize>>,
}

#[derive(Debug, Clone, PartialEq)]
struct Entry {
    name: String,
    value: Option<Place>,
    outer: Option<usize>,
}

impl Scopes {
    /// A new entry, `name` bound inside `outer`; its index.
    pub fn bind(&mut self, name: &str, value: Option<Place>, outer: Option<usize>) -> usize {
        self.entries.push(Entry {
            name: name.to_owned(),
            value,
            outer,
        });
        self.entries.len() - 1
    }

    /// The next place has `innermost` in scope.
    pub fn place(&mut self, innermost: Option<usize>) {
        self.at.push(innermost);
    }

    /// The names visible at `place` with what `seen` says they are; at no place, none.
    pub fn names_at(&self, place: Option<Place>, seen: &Seen) -> Names {
        let chain = place.and_then(|place| self.at.get(place.0 as usize).copied().flatten());
        self.names_from(chain, seen)
    }

    /// The names visible after the definition whose value is at `value`, itself included.
    pub fn names_after(&self, value: Place, seen: &Seen) -> Names {
        let defines = |entry: &Entry| entry.value == Some(value);
        self.names_from(self.entries.iter().rposition(defines), seen)
    }

    fn names_from(&self, mut chain: Option<usize>, seen: &Seen) -> Names {
        let mut met: Vec<&str> = Vec::new();
        let mut named = Vec::new();
        while let Some(index) = chain {
            let entry = &self.entries[index];
            chain = entry.outer;
            if met.contains(&entry.name.as_str()) {
                continue;
            }
            met.push(&entry.name);
            let Some(value) = entry.value.and_then(|value| seen.get(&value)) else {
                continue;
            };
            named.extend(pieces(&entry.name, &value.shifted(-1)));
        }
        Names::new(named)
    }
}

/// `value` named `name` when it is data, and each field of a record as `name.field`.
fn pieces(name: &str, value: &Value) -> Vec<(String, Data)> {
    let whole = match value {
        Value::Data { data, .. } => Some((name.to_owned(), data.clone())),
        _ => None,
    };
    let fields = record::fields(value).unwrap_or_default();
    let fields = fields.into_iter().filter_map(|(field, value)| match value {
        Value::Data { data, .. } => Some((format!("{name}.{field}"), data)),
        _ => None,
    });
    whole.into_iter().chain(fields).collect()
}
