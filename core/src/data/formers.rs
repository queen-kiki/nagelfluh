//! The formers of data beside `|`, `,` and `&`: boxes and what is taken out of them, `T*`,
//! moving levels, and the types every program starts from: the base types, `Atom`, `Atom@n`
//! and `Any`.

use std::sync::Arc;

use super::{
    DataError,
    atoms::Atoms,
    hedge::{Data, Item, Later, Name, Place},
    label::Label,
    leaf::{Kind, Level},
    leaf_set::LeafSet,
};
use crate::deep::deep;

impl Data {
    /// `{content}`, or `label: content`: a box around each tuple.
    pub fn boxed(&self, label: Label) -> Data {
        Data::atoms(Atoms::boxed(label, self.clone()))
    }

    /// `T*`: every run of atoms of `self`, which holds single atoms only.
    pub fn many(&self) -> Result<Data, DataError> {
        // `Atom* = Any` [10.8], `Atom@(n+1)* = Univ n` [10.9]
        let name = match self.known_as() {
            Name::Atom => Name::Anything,
            Name::AtomOn(level) => Name::Univ(level - 1),
            _ => Name::None,
        };
        Ok(self.runs()?.named(name))
    }

    /// `self*` of data that names no recursive type from outside it, worked out at once: an
    /// error here, not when the run is looked at, where a tuple of it is not one atom.
    pub fn many_at_once(&self) -> Result<Data, DataError> {
        Data::from_sequences(self.forced()?).many()
    }

    fn runs(&self) -> Result<Data, DataError> {
        if self
            .alternatives()
            .iter()
            .flatten()
            .any(|item| matches!(item, Item::Later(_)))
        {
            return Ok(Data::later(Later::Star(Arc::new(self.clone()))));
        }
        let mut atoms = Atoms::nothing();
        for alternative in self.alternatives() {
            let [Item::Now(Place::One(one))] = alternative.as_slice() else {
                return Err(DataError::ManyOfTuples);
            };
            atoms = atoms.union(one);
        }
        Ok(Data::from_alternatives([vec![Item::many(atoms)]]))
    }

    /// The numbers after some number of the data, on its level, or before some number of it.
    /// What in the data is not one number has none. A relation between numbers, as data:
    /// what is larger than `x`.
    pub fn beyond(&self, after: bool) -> Data {
        let single = self.alternatives().iter().filter_map(|alternative| {
            let [Item::Now(Place::One(atoms))] = alternative.as_slice() else {
                return None;
            };
            Some(vec![Item::one(Atoms::leaves(atoms.leaves.beyond(after)))])
        });
        Data::from_alternatives(single)
    }

    /// The data with every leaf moved `by` levels: `lift` is one level up.
    pub fn shifted(&self, by: Level) -> Data {
        // `lift Any = Any`, `lift Atom = Atom` [10.14], `lift Atom@n = Atom@(n+1)` [10.15]
        let name = match self.known_as() {
            Name::Anything | Name::Atom => return self.clone(),
            Name::AtomOn(level) => Name::AtomOn(level + by),
            Name::Univ(level) => Name::Univ(level + by),
            Name::Recursive(variable, description) => {
                Name::Recursive(*variable, Arc::new(description.shifted(by)))
            }
            Name::None => Name::None,
        };
        self.moved(by).named(name)
    }

    fn moved(&self, by: Level) -> Data {
        deep(|| {
            let shift = |item: &Item| match item {
                Item::Now(Place::One(atoms)) => Item::one(atoms.shifted(by)),
                Item::Now(Place::Many(atoms)) => Item::many(atoms.shifted(by)),
                Item::Later(Later::Var(variable)) => Item::Later(Later::Var(*variable)),
                Item::Later(Later::Mu(variable, description)) => {
                    Item::Later(Later::Mu(*variable, Arc::new(description.shifted(by))))
                }
                Item::Later(Later::Both(first, second)) => Item::Later(Later::Both(
                    Arc::new(first.shifted(by)),
                    Arc::new(second.shifted(by)),
                )),
                Item::Later(Later::Star(of)) => Item::Later(Later::Star(Arc::new(of.shifted(by)))),
            };
            let alternatives = self.alternatives().iter();
            Data::from_alternatives(
                alternatives.map(|alternative| alternative.iter().map(shift).collect()),
            )
        })
    }

    /// What the boxes labelled `label` hold, of the tuples that are one such box.
    pub fn unboxed(&self, label: &Label) -> Result<Data, DataError> {
        let mut contents = Data::nothing();
        for alternative in self.forced()? {
            for (at, place) in alternative.iter().enumerate() {
                let others_may_be_empty = alternative
                    .iter()
                    .enumerate()
                    .all(|(other, place)| other == at || matches!(place, Place::Many(_)));
                if others_may_be_empty {
                    let (Place::One(atoms) | Place::Many(atoms)) = place;
                    contents = contents.sum(atoms.boxes.content(label));
                }
            }
        }
        Ok(contents)
    }

    /// `t.l`: what the boxes labelled `label` hold, anywhere in a tuple.
    pub fn got(&self, label: &Label) -> Result<Data, DataError> {
        let mut contents = Data::nothing();
        for place in self.forced()?.iter().flatten() {
            let (Place::One(atoms) | Place::Many(atoms)) = place;
            contents = contents.sum(atoms.boxes.content(label));
        }
        Ok(contents)
    }

    /// `t.i`: the atom at position `index` of each tuple.
    pub fn projected(&self, index: usize) -> Result<Data, DataError> {
        let mut atoms = Atoms::nothing();
        for alternative in self.forced()? {
            atoms = atoms.union(&atoms_at(&alternative, index));
        }
        Ok(Data::atoms(atoms))
    }

    /// Every leaf of the kinds `kinds` on `level`: a base type.
    pub fn kinds(kinds: &[Kind], level: Level) -> Data {
        Data::atoms(Atoms::leaves(LeafSet::kinds(kinds, level)))
    }

    /// `Atom@n`: every single atom on `level`: a leaf on it, or a box of atoms on it.
    pub fn atom_on(level: Level) -> Result<Data, DataError> {
        Ok(Self::atom_of(LeafSet::on(level))?.named(Name::AtomOn(level)))
    }

    /// `Atom`: every single atom.
    pub fn atom() -> Result<Data, DataError> {
        Ok(Self::atom_of(LeafSet::every())?.named(Name::Atom))
    }

    /// `Any`: every tuple.
    pub fn anything() -> Result<Data, DataError> {
        Self::atom()?.many()
    }

    /// The single atoms that are a leaf of `leaves` or a box of such atoms.
    fn atom_of(leaves: LeafSet) -> Result<Data, DataError> {
        let (variable, itself) = Data::variable();
        let boxes = Atoms::any_box(itself.many()?);
        Data::recursive(variable, &Data::atoms(Atoms::leaves(leaves).union(&boxes)))
    }
}

/// The atoms that may stand at position `index` of a tuple of the sequence.
fn atoms_at(sequence: &[Place], index: usize) -> Atoms {
    match sequence.split_first() {
        None => Atoms::nothing(),
        Some((Place::One(atoms), rest)) => match index.checked_sub(1) {
            None => atoms.clone(),
            Some(before) => atoms_at(rest, before),
        },
        Some((Place::Many(atoms), rest)) => {
            let skipped = atoms_at(rest, index);
            match index.checked_sub(1) {
                None => atoms.union(&skipped),
                Some(before) => atoms_at(sequence, before).union(&skipped),
            }
        }
    }
}

impl Atoms {
    fn shifted(&self, by: Level) -> Atoms {
        let mut shifted = self.with_contents(|content| content.shifted(by));
        shifted.leaves = self.leaves.shifted(by);
        shifted
    }
}
