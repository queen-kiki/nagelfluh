//! Data: a set of flat tuples of atoms, written as alternatives, each a sequence of items. An
//! item is a place for one atom of a set, a place for any run of atoms of a set (`T*`), or a
//! part worked out when it is looked at: a recursive type, or what two recursive types share.
//! Here: the type, its normal form, `|` and `,`. Deciding and the other formers are in the
//! files beside this one. Over 300 lines: the type, what is kept about it, and its drop.

use std::{collections::BTreeSet, sync::Arc};

use super::{
    DataError,
    atoms::Atoms,
    leaf::{Leaf, Level},
    leaf_set::LeafSet,
};

/// The most alternatives one piece of data may have. `,` and `&` multiply their number, so this
/// bounds the work and memory of building one piece.
pub const MAX_ALTERNATIVES: usize = 4096;

/// A set of flat tuples of atoms.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Data {
    alternatives: BTreeSet<Vec<Item>>,
    /// Whether no part of the data waits to be worked out, at any depth: it is then finite in
    /// depth, and a walk into it ends without remembering where it has been.
    plain: bool,
    /// For plain data: whether it holds a tuple.
    plain_and_inhabited: bool,
    /// The name the data is known by, when it was made as one of the types that have one.
    known_as: Hint,
}

/// How data was made, where that says it shorter than its alternatives do: the types known by
/// a name [10.2], [10.3], [10.5], and a recursive type by its description [16.1]. `Any` holds
/// every tuple of data, so every question about it has its answer at once.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub(super) enum Name {
    #[default]
    None,
    Anything,
    Atom,
    AtomOn(Level),
    /// `Univ n`, `Atom@(n+1)*` [10.9]
    Univ(Level),
    /// `μ variable. description`
    Recursive(Variable, Arc<Data>),
}

/// Something known about data that says nothing new about which tuples it holds: equality,
/// order and hash ignore it.
#[derive(Clone, Debug, Default)]
pub(super) struct Hint(pub(super) Name);

impl PartialEq for Hint {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for Hint {}

impl PartialOrd for Hint {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Hint {
    fn cmp(&self, _: &Self) -> std::cmp::Ordering {
        std::cmp::Ordering::Equal
    }
}

impl std::hash::Hash for Hint {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

impl Drop for Data {
    /// Box by box, so that deeply nested data does not overflow the stack.
    fn drop(&mut self) {
        if self.alternatives.is_empty() {
            return;
        }
        let mut waiting = Vec::new();
        take_contents(std::mem::take(&mut self.alternatives), &mut waiting);
        while let Some(content) = waiting.pop() {
            if let Some(mut data) = Arc::into_inner(content) {
                take_contents(std::mem::take(&mut data.alternatives), &mut waiting);
            }
        }
    }
}

/// What the boxes and the waiting parts of `alternatives` hold, taken out of them.
fn take_contents(alternatives: BTreeSet<Vec<Item>>, into: &mut Vec<Arc<Data>>) {
    for item in alternatives.into_iter().flatten() {
        match item {
            Item::Now(Place::One(mut atoms) | Place::Many(mut atoms)) => {
                atoms.take_contents(into);
            }
            Item::Later(Later::Mu(_, content) | Later::Star(content)) => into.push(content),
            Item::Later(Later::Both(first, second)) => into.extend([first, second]),
            Item::Later(Later::Var(_)) => {}
        }
    }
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
            plain: true,
            plain_and_inhabited: false,
            known_as: Hint(Name::None),
        }
    }

    /// `()`
    pub fn unit() -> Self {
        Data {
            alternatives: BTreeSet::from([Vec::new()]),
            plain: true,
            plain_and_inhabited: true,
            known_as: Hint(Name::None),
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
        let plain = kept.iter().flatten().all(|item| match item {
            Item::Later(_) => false,
            Item::Now(Place::One(atoms) | Place::Many(atoms)) => atoms.contents_all(Data::is_plain),
        });
        // A place for one atom takes a leaf, or a box of what holds a tuple; a run takes none.
        let takes_an_atom = |item: &Item| match item {
            Item::Now(Place::One(atoms)) => {
                !atoms.leaves.is_nothing()
                    || !atoms.contents_all(|content| !content.plain_and_inhabited)
            }
            Item::Now(Place::Many(_)) | Item::Later(_) => true,
        };
        let inhabited = kept
            .iter()
            .any(|alternative| alternative.iter().all(takes_an_atom));
        Data {
            alternatives: kept,
            plain,
            plain_and_inhabited: plain && inhabited,
            known_as: Hint(Name::None),
        }
    }

    /// Whether no part of the data waits to be worked out, at any depth.
    pub(super) fn is_plain(&self) -> bool {
        self.plain
    }

    /// For plain data: whether it holds a tuple.
    pub(super) fn plain_and_inhabited(&self) -> bool {
        self.plain_and_inhabited
    }

    /// Whether the data is known to be `Any`, which holds every tuple of data. `false` says
    /// nothing.
    pub(super) fn known_as_anything(&self) -> bool {
        self.known_as.0 == Name::Anything
    }

    /// How the data was made, when that is kept.
    pub(super) fn known_as(&self) -> &Name {
        &self.known_as.0
    }

    /// The data, known by `name`.
    pub(super) fn named(mut self, name: Name) -> Data {
        self.known_as = Hint(name);
        self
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
        if other.is_nothing() {
            return self.clone();
        }
        if self.is_nothing() {
            return other.clone();
        }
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
