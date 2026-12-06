//! Data: a set of flat tuples of atoms, written as alternatives, each a sequence of items. An
//! item is a place for one atom of a set, a place for any run of atoms of a set (`T*`), or a
//! part worked out when it is looked at: a recursive type, or what two recursive types share. Here: the type, its normal
//! form, `|` and `,`. Deciding and the other formers are in the files beside this one.

use std::{collections::BTreeSet, sync::Arc};

use super::{DataError, atoms::Atoms, leaf::Leaf, leaf_set::LeafSet};

/// The most alternatives one piece of data may have. `,` and `&` multiply their number, so this
/// bounds the work and memory of building one piece.
pub const MAX_ALTERNATIVES: usize = 4096;

/// A set of flat tuples of atoms.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Data {
    alternatives: BTreeSet<Vec<Item>>,
}

/// One place of an alternative.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(super) enum Item {
    Now(Place),
    /// A set of tuples that is worked out when it is looked at.
    Later(Later),
}

/// A place that is worked out: it says which atoms may stand there.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(super) enum Place {
    /// One atom of the set.
    One(Atoms),
    /// Any run of atoms of the set: `T*`.
    Many(Atoms),
}

/// An alternative that is worked out.
pub(super) type Sequence = Vec<Place>;

/// The name of a recursive type inside its own description.
pub type Variable = u64;

/// A part of data that is worked out when it is looked at (`Data::forced`). Only what a box
/// holds keeps such parts, which is what lets a type hold itself.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(super) enum Later {
    /// A recursive type, by its description, in which `Var` of the same variable is the type.
    Mu(Variable, Arc<Data>),
    /// A recursive type inside its own description.
    Var(Variable),
    /// What two sets share.
    Both(Arc<Data>, Arc<Data>),
    /// Any run of the single atoms of a set.
    Star(Arc<Data>),
}

impl Item {
    pub(super) fn one(atoms: Atoms) -> Item {
        Item::Now(Place::One(atoms))
    }

    pub(super) fn many(atoms: Atoms) -> Item {
        Item::Now(Place::Many(atoms))
    }
}

impl Data {
    /// `!`
    pub fn nothing() -> Self {
        Data {
            alternatives: BTreeSet::new(),
        }
    }

    /// `()`
    pub fn unit() -> Self {
        Data {
            alternatives: BTreeSet::from([Vec::new()]),
        }
    }

    /// One atom of `atoms`.
    pub fn atoms(atoms: Atoms) -> Self {
        Data::from_alternatives([vec![Item::one(atoms)]])
    }

    pub fn leaf(leaf: &Leaf) -> Self {
        Data::atoms(Atoms::leaves(LeafSet::one(leaf)))
    }

    pub(super) fn later(later: Later) -> Self {
        Data::from_alternatives([vec![Item::Later(later)]])
    }

    /// The normal form of these alternatives: none with a place no atom can take, no run of
    /// nothing, and the alternatives of one atom put together as one.
    pub(super) fn from_alternatives(alternatives: impl IntoIterator<Item = Vec<Item>>) -> Self {
        let mut single = Atoms::nothing();
        let mut kept = BTreeSet::new();
        for mut alternative in alternatives {
            alternative
                .retain(|item| !matches!(item, Item::Now(Place::Many(run)) if run.is_nothing()));
            let no_atom =
                |item: &Item| matches!(item, Item::Now(Place::One(one)) if one.is_nothing());
            if alternative.iter().any(no_atom) {
                continue;
            }
            match alternative.as_slice() {
                [Item::Now(Place::One(atoms))] => single = single.union(atoms),
                _ => {
                    kept.insert(alternative);
                }
            }
        }
        if !single.is_nothing() {
            kept.insert(vec![Item::one(single)]);
        }
        Data { alternatives: kept }
    }

    /// The data of alternatives that are worked out.
    pub(super) fn from_sequences(sequences: impl IntoIterator<Item = Sequence>) -> Self {
        let alternatives = sequences.into_iter();
        Data::from_alternatives(
            alternatives.map(|places| places.into_iter().map(Item::Now).collect()),
        )
    }

    pub(super) fn alternatives(&self) -> &BTreeSet<Vec<Item>> {
        &self.alternatives
    }

    /// Whether no alternative is written. Data that turns out empty when looked at is not seen
    /// here; `is_nothing` in `decide.rs` sees it.
    pub fn is_nothing(&self) -> bool {
        self.alternatives.is_empty()
    }

    /// `a | b`
    pub fn sum(&self, other: &Data) -> Data {
        Data::from_alternatives(self.alternatives.iter().chain(&other.alternatives).cloned())
    }

    /// `a, b`: every tuple of `self` followed by every tuple of `other`.
    pub fn tuple(&self, other: &Data) -> Result<Data, DataError> {
        if self
            .alternatives
            .len()
            .saturating_mul(other.alternatives.len())
            > MAX_ALTERNATIVES
        {
            return Err(DataError::TooManyAlternatives {
                limit: MAX_ALTERNATIVES,
            });
        }
        let pairs = self.alternatives.iter().flat_map(|first| {
            other
                .alternatives
                .iter()
                .map(move |second| [first.as_slice(), second].concat())
        });
        Ok(Data::from_alternatives(pairs))
    }
}
