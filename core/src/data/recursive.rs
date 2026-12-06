//! Recursive types, and working out the parts of data that wait (`Later`). A recursive type
//! names itself only inside a box, so working out one layer always ends.

use std::sync::{
    Arc,
    atomic::{AtomicU64, Ordering},
};

use super::{
    DataError,
    hedge::{Data, Item, Later, MAX_ALTERNATIVES, Place, Sequence, Variable},
};
use crate::deep::deep;

/// The next name for a recursive type.
static NEXT_VARIABLE: AtomicU64 = AtomicU64::new(0);

impl Data {
    /// A name for a recursive type and the data that stands for the type in its description.
    pub fn variable() -> (Variable, Data) {
        let variable = NEXT_VARIABLE.fetch_add(1, Ordering::Relaxed);
        (variable, Data::later(Later::Var(variable)))
    }

    /// `μ T. description`: the least data that is its own description. The description names
    /// the type, the data of `variable`, only inside boxes.
    pub fn recursive(variable: Variable, description: &Data) -> Result<Data, DataError> {
        if description.names_outside_a_box(variable) {
            return Err(DataError::Unguarded);
        }
        let layers = Later::Mu(variable, Arc::new(description.clone())).now()?;
        Ok(layers)
    }

    /// Whether the description names the recursive type `variable` outside every box.
    fn names_outside_a_box(&self, variable: Variable) -> bool {
        let names = |item: &Item| match item {
            Item::Now(_) => false,
            Item::Later(Later::Var(named)) => *named == variable,
            Item::Later(Later::Mu(bound, inner)) => {
                *bound != variable && inner.names_outside_a_box(variable)
            }
            Item::Later(Later::Both(first, second)) => {
                first.names_outside_a_box(variable) || second.names_outside_a_box(variable)
            }
            Item::Later(Later::Star(of)) => of.names_outside_a_box(variable),
        };
        self.alternatives().iter().flatten().any(names)
    }

    /// The alternatives with every part that waits worked out, down to the boxes.
    pub(super) fn forced(&self) -> Result<Vec<Sequence>, DataError> {
        let mut done = Vec::new();
        let mut waiting: Vec<Vec<Item>> = self.alternatives().iter().cloned().collect();
        while let Some(alternative) = waiting.pop() {
            if done.len() + waiting.len() > MAX_ALTERNATIVES {
                return Err(DataError::TooManyAlternatives {
                    limit: MAX_ALTERNATIVES,
                });
            }
            let first_later = alternative
                .iter()
                .enumerate()
                .find_map(|(at, item)| match item {
                    Item::Later(later) => Some((at, later)),
                    Item::Now(_) => None,
                });
            match first_later {
                None => done.push(worked_out(alternative)),
                Some((at, later)) => {
                    for middle in later.now()?.alternatives() {
                        let (before, after) = (&alternative[..at], &alternative[at + 1..]);
                        waiting.push([before, middle.as_slice(), after].concat());
                    }
                }
            }
        }
        Ok(done)
    }

    /// The data with the recursive type `variable` replaced by `by`.
    pub(super) fn substituted(&self, variable: Variable, by: &Later) -> Data {
        deep(|| {
            let alternatives = self.alternatives().iter();
            Data::from_alternatives(alternatives.map(|alternative| {
                alternative
                    .iter()
                    .map(|item| item.substituted(variable, by))
                    .collect()
            }))
        })
    }

    /// Whether no part of the data waits, at any depth.
    pub(super) fn is_plain(&self) -> bool {
        deep(|| {
            self.alternatives().iter().flatten().all(|item| match item {
                Item::Later(_) => false,
                Item::Now(Place::One(atoms) | Place::Many(atoms)) => {
                    atoms.contents_all(Data::is_plain)
                }
            })
        })
    }
}

/// An alternative without parts that wait, as the places it is.
fn worked_out(alternative: Vec<Item>) -> Sequence {
    let places = alternative.into_iter().filter_map(|item| match item {
        Item::Now(place) => Some(place),
        Item::Later(_) => None,
    });
    places.collect()
}

impl Item {
    fn substituted(&self, variable: Variable, by: &Later) -> Item {
        let inside = |data: &Arc<Data>| Arc::new(data.substituted(variable, by));
        match self {
            Item::Now(Place::One(atoms)) => {
                Item::one(atoms.with_contents(|content| content.substituted(variable, by)))
            }
            Item::Now(Place::Many(atoms)) => {
                Item::many(atoms.with_contents(|content| content.substituted(variable, by)))
            }
            Item::Later(Later::Var(named)) if *named == variable => Item::Later(by.clone()),
            Item::Later(Later::Var(_)) => self.clone(),
            // A description that binds the same name again means its own type by it.
            Item::Later(Later::Mu(bound, _)) if *bound == variable => self.clone(),
            Item::Later(Later::Mu(bound, inner)) => Item::Later(Later::Mu(*bound, inside(inner))),
            Item::Later(Later::Both(first, second)) => {
                Item::Later(Later::Both(inside(first), inside(second)))
            }
            Item::Later(Later::Star(of)) => Item::Later(Later::Star(inside(of))),
        }
    }
}

impl Later {
    /// One layer of this part: data whose own parts that wait are inside boxes, or are again
    /// parts that `forced` works out.
    pub(super) fn now(&self) -> Result<Data, DataError> {
        match self {
            Later::Mu(variable, description) => Ok(description.substituted(*variable, self)),
            Later::Var(_) => Err(DataError::Unguarded),
            Later::Both(first, second) => first.meet(second),
            Later::Star(of) => Data::from_sequences(of.forced()?).many(),
        }
    }
}
