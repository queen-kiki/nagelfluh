//! Single tuples: the points of data. Data of finitely many tuples can be listed, which is how
//! `fold` walks a value, and a single tuple can be asked of any data.

use std::sync::Arc;

use super::{
    DataError,
    atoms::Atoms,
    hedge::{Data, Place},
    label::Label,
    leaf::Leaf,
    leaf_set::LeafSet,
};
use crate::deep::deep;

/// One atom: a leaf, or a box with its label and the tuple it holds.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Atom {
    Leaf(Leaf),
    /// What the box holds is shared: a copy of a box is not a copy of all that is in it.
    Box(Label, Arc<[Atom]>),
}

/// One flat tuple of atoms.
pub type Tuple = Vec<Atom>;

impl Data {
    /// The data that holds `tuple` and nothing else.
    pub fn of_tuple(tuple: &[Atom]) -> Data {
        deep(|| {
            let places = tuple.iter().map(|atom| {
                Place::One(match atom {
                    Atom::Leaf(leaf) => Atoms::leaves(LeafSet::one(leaf)),
                    Atom::Box(label, content) => {
                        Atoms::boxed(label.clone(), Data::of_tuple(content))
                    }
                })
            });
            Data::from_sequences([places.collect()])
        })
    }

    /// Whether the data holds `tuple`. Exact.
    pub fn holds(&self, tuple: &[Atom]) -> Result<bool, DataError> {
        Data::of_tuple(tuple).within(self)
    }

    /// The alternatives of the data, each as its places in order: the atoms that may stand
    /// there, and whether the place is a run of them.
    pub fn places(&self) -> Result<Vec<Vec<(Atoms, bool)>>, DataError> {
        let place = |place: Place| match place {
            Place::One(atoms) => (atoms, false),
            Place::Many(atoms) => (atoms, true),
        };
        let alternatives = self.forced()?.into_iter();
        Ok(alternatives
            .map(|alternative| alternative.into_iter().map(place).collect())
            .collect())
    }

    /// The tuples of the data when they are finitely many and at most `limit`.
    pub fn tuples(&self, limit: usize) -> Result<Option<Vec<Tuple>>, DataError> {
        if !self.is_plain() {
            return Ok(None);
        }
        let mut tuples = Vec::new();
        for alternative in self.forced()? {
            let Some(of_alternative) = deep(|| tuples_of(&alternative, limit))? else {
                return Ok(None);
            };
            tuples.extend(of_alternative);
            if tuples.len() > limit {
                return Ok(None);
            }
        }
        tuples.sort();
        tuples.dedup();
        Ok(Some(tuples))
    }
}

/// The tuples of one alternative, when it has no run and its atoms are finitely many.
fn tuples_of(alternative: &[Place], limit: usize) -> Result<Option<Vec<Tuple>>, DataError> {
    let mut tuples = vec![Vec::new()];
    for place in alternative {
        let Place::One(atoms) = place else {
            return Ok(None);
        };
        let Some(choices) = atoms_of(atoms, limit)? else {
            return Ok(None);
        };
        if tuples.len().saturating_mul(choices.len()) > limit {
            return Ok(None);
        }
        let longer = tuples.iter().flat_map(|tuple| {
            choices
                .iter()
                .map(move |atom| tuple.iter().chain([atom]).cloned().collect())
        });
        tuples = longer.collect();
    }
    Ok(Some(tuples))
}

/// The atoms of a set, when they are finitely many.
fn atoms_of(atoms: &Atoms, limit: usize) -> Result<Option<Vec<Atom>>, DataError> {
    let Some(leaves) = atoms.leaves.finite() else {
        return Ok(None);
    };
    if !atoms.boxes.others().is_nothing() {
        return Ok(None);
    }
    let mut found: Vec<Atom> = leaves.into_iter().map(Atom::Leaf).collect();
    for label in atoms.boxes.labels() {
        let Some(contents) = atoms.boxes.content(label).tuples(limit)? else {
            return Ok(None);
        };
        found.extend(
            contents
                .into_iter()
                .map(|content| Atom::Box(label.clone(), content.into())),
        );
    }
    Ok(Some(found))
}
