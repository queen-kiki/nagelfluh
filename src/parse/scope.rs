//! Scope: what a name means where it is written. A binder (a definition, a parameter, a
//! recursive type, a `use`) puts its name in scope over what follows it, and a name is the set
//! of all its definitions in scope there: nothing hides another. As data, the scope at a place
//! is one labelled box per binder, `(x: a) | (x: b) | (y: c)`, and a name `x` is its `.x`, which
//! is `a | b` [9.2], [9.3]; so the order and the nesting of the binders do not matter, and a
//! definition repeated changes nothing [2.4] to [2.6].
//!
//! `Scope` is the binders around the part of a program being resolved, which turn a name into
//! its variables; `Scopes` is what it records, the names in scope at each place and where each
//! definition's value is, so that what is printed for a place can be written with the names
//! visible there. Entries form chains, innermost first; a parameter is an entry without a
//! value, whose name then has no value to be printed by. A name's value is what a check saw at
//! its values' places, one level down to sit with the types it is compared to; a record also
//! names its fields, `name.field`. Knows programs' places and values; nothing of syntax.

use nagelfluh_core::{
    data::{Data, Names},
    program::{Place, Program},
    run::Seen,
    value::Value,
};

use super::{record, warnings::Join};

/// What is known of a binder's value while its scope is resolved, for `use e.*`, whose labels
/// must be known where it is written: its value; the program of it, worked out when asked; or
/// something of the domain a program gives, for a parameter.
#[derive(Clone)]
pub enum Known {
    Nothing,
    Value(Value),
    Program(Program),
    Within(Program),
}

/// A binder: its name, where its value is, what is known of it, and the entry of the chain
/// innermost before it.
struct Binder {
    name: String,
    value: Option<Place>,
    known: Known,
    outer: Option<usize>,
}

/// The binders around the part of a program being resolved, innermost last; and the record of
/// every place.
#[derive(Default)]
pub struct Scope {
    binders: Vec<Binder>,
    chain: Option<usize>,
    record: Scopes,
}

impl Scope {
    /// `name` bound from here on, its value at `value` when it is defined, and what is known
    /// of it.
    pub fn enter(&mut self, name: &str, value: Option<Place>, known: Known) {
        if let Some(new) = value {
            let same = self.binders.iter().filter(|binder| binder.name == name);
            let earlier: Vec<Place> = same.filter_map(|binder| binder.value).collect();
            if !earlier.is_empty() {
                self.record.joins.push(Join { new, earlier });
            }
        }
        let recorded = match (&value, &known) {
            (None, Known::Value(known)) => Some(known.clone()),
            _ => None,
        };
        self.binders.push(Binder {
            name: name.to_owned(),
            value,
            known,
            outer: self.chain,
        });
        self.chain = Some(self.record.bind(name, value, recorded, self.chain));
    }

    /// The innermost binder no longer bound.
    pub fn leave(&mut self) {
        let binder = self
            .binders
            .pop()
            .expect("a binder is left after it is entered");
        self.chain = binder.outer;
    }

    /// The variables `name` is, one per binder of it around, innermost first: how many binders
    /// are inside each.
    pub fn variables(&self, name: &str) -> Vec<usize> {
        let inside = self.binders.iter().rev().enumerate();
        inside
            .filter(|(_, binder)| binder.name == name)
            .map(|(index, _)| index)
            .collect()
    }

    /// How many binders are around.
    pub fn depth(&self) -> usize {
        self.binders.len()
    }

    /// What is known of the binder at `position`, counted from the outermost.
    pub fn known(&self, position: usize) -> &Known {
        &self.binders[position].known
    }

    /// The next place has what is in scope here.
    pub fn place(&mut self) {
        self.record.place(self.chain);
    }

    /// What was recorded.
    pub fn recorded(self) -> Scopes {
        self.record
    }
}

/// See the module comment.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Scopes {
    entries: Vec<Entry>,
    /// Each definition of a name with definitions before it in scope, and where they are.
    joins: Vec<Join>,
    /// The innermost entry in scope at each place, by the place's number.
    at: Vec<Option<usize>>,
}

#[derive(Debug, Clone, PartialEq)]
struct Entry {
    name: String,
    value: Option<Place>,
    /// The value of a binder that has no place, when it is known where it is written: a label
    /// of `use e.*`.
    known: Option<Value>,
    outer: Option<usize>,
}

impl Scopes {
    /// Each definition of a name with definitions before it in scope (`warnings.rs`).
    pub fn joins(&self) -> &[Join] {
        &self.joins
    }

    /// A new entry, `name` bound inside `outer`; its index.
    fn bind(
        &mut self,
        name: &str,
        value: Option<Place>,
        known: Option<Value>,
        outer: Option<usize>,
    ) -> usize {
        self.entries.push(Entry {
            name: name.to_owned(),
            value,
            known,
            outer,
        });
        self.entries.len() - 1
    }

    /// The next place has `innermost` in scope.
    fn place(&mut self, innermost: Option<usize>) {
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

    /// The names on the chain from `chain` out, each the set of its definitions' values, one
    /// level down; a name one of whose definitions has no value seen, and a name no source can
    /// write, are left out. Only the data in a value is named, so only that is moved down.
    fn names_from(&self, mut chain: Option<usize>, seen: &Seen) -> Names {
        let mut values: Vec<(&str, Option<Pieces>)> = Vec::new();
        while let Some(index) = chain {
            let entry = &self.entries[index];
            chain = entry.outer;
            if !written(&entry.name) {
                continue;
            }
            let seen_at = entry.value.and_then(|value| seen.get(&value)).cloned();
            // What a check sees at a value's place is its type, one level up from it.
            let value = seen_at.or_else(|| entry.known.as_ref().map(|known| known.shifted(1)));
            let named = value.map(|value| pieces(&entry.name, &value));
            match values.iter_mut().find(|(name, _)| *name == entry.name) {
                Some((_, joined)) => *joined = joined.take().zip(named).map(join_pieces),
                None => values.push((&entry.name, named)),
            }
        }
        let named: Vec<(String, Data)> = values
            .into_iter()
            .filter_map(|(_, named)| named)
            .flatten()
            .map(|(name, data)| (name, data.shifted(-1)))
            .collect();
        Names::new(named)
    }
}

/// The data of a value a name names, and of each field of it, `name.field`.
type Pieces = Vec<(String, Data)>;

/// Whether a source can write `name`: the resolver binds some it cannot.
fn written(name: &str) -> bool {
    name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// The pieces of two definitions of one name joined: each piece both have, as the sum of the
/// two; one that only one of them has is no piece of the name.
fn join_pieces((first, second): (Pieces, Pieces)) -> Pieces {
    first
        .into_iter()
        .filter_map(|(name, data)| {
            let (_, more) = second.iter().find(|(other, _)| *other == name)?;
            Some((name, data.sum(more)))
        })
        .collect()
}

/// `value` named `name` when it is data, and each field of a record as `name.field`.
fn pieces(name: &str, value: &Value) -> Pieces {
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
