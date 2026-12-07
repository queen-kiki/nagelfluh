//! Sets of single atoms: leaves, and boxes by label with what the boxes may hold. A label is
//! part of its box and has no level. Knows data only as what a box holds.

use std::{
    cmp::Ordering,
    collections::BTreeMap,
    hash::{Hash, Hasher},
    sync::Arc,
};

use super::{DataError, hedge::Data, leaf_set::LeafSet};

/// The most leaves a set is taken apart into, one by one, to show it within alternatives.
const MAX_PARTS: usize = 64;

/// The label of a box; `None` for a box without one.
pub type Label = Option<Arc<str>>;

/// A set of single atoms.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Atoms {
    pub(super) leaves: LeafSet,
    pub(super) boxes: Boxes,
}

/// A set of boxes: what the boxes with each listed label may hold, and what the boxes with any
/// other label may hold.
#[derive(Clone, Debug)]
pub(super) struct Boxes {
    by_label: BTreeMap<Label, Arc<Data>>,
    others: Arc<Data>,
}

/// The order of what two boxes hold; a piece is not read to compare it with itself. Nested
/// data shares what its boxes hold, so comparing it stays in step with its size.
fn contents_ordered(mine: &Arc<Data>, theirs: &Arc<Data>) -> Ordering {
    if Arc::ptr_eq(mine, theirs) {
        Ordering::Equal
    } else {
        mine.cmp(theirs)
    }
}

impl Ord for Boxes {
    fn cmp(&self, other: &Boxes) -> Ordering {
        let mut mine = self.by_label.iter();
        let mut theirs = other.by_label.iter();
        loop {
            let ordered = match (mine.next(), theirs.next()) {
                (None, None) => break,
                (None, Some(_)) => Ordering::Less,
                (Some(_), None) => Ordering::Greater,
                (Some((label, content)), Some((other_label, other_content))) => label
                    .cmp(other_label)
                    .then_with(|| contents_ordered(content, other_content)),
            };
            if ordered != Ordering::Equal {
                return ordered;
            }
        }
        contents_ordered(&self.others, &other.others)
    }
}

impl PartialOrd for Boxes {
    fn partial_cmp(&self, other: &Boxes) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for Boxes {
    fn eq(&self, other: &Boxes) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for Boxes {}

impl Hash for Boxes {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.by_label.hash(state);
        self.others.hash(state);
    }
}

impl Boxes {
    fn none() -> Self {
        Boxes {
            by_label: BTreeMap::new(),
            others: Arc::new(Data::nothing()),
        }
    }

    fn new(by_label: BTreeMap<Label, Arc<Data>>, others: Arc<Data>) -> Self {
        let mut boxes = Boxes { by_label, others };
        boxes.by_label.retain(|_, content| *content != boxes.others);
        boxes
    }

    /// What a box labelled `label` may hold.
    pub(super) fn content(&self, label: &Label) -> &Arc<Data> {
        self.by_label.get(label).unwrap_or(&self.others)
    }

    /// What the boxes with a label that is not listed may hold.
    pub(super) fn others(&self) -> &Arc<Data> {
        &self.others
    }

    /// The labels listed here.
    pub(super) fn labels(&self) -> impl Iterator<Item = &Label> {
        self.by_label.keys()
    }

    /// Whether no content is written: there may still be boxes whose content turns out empty.
    pub(super) fn is_nothing(&self) -> bool {
        self.others.is_nothing() && self.by_label.values().all(|content| content.is_nothing())
    }

    /// The boxes of both, label by label, their contents put together by `content`.
    pub(super) fn combined(
        &self,
        other: &Boxes,
        mut content: impl FnMut(&Arc<Data>, &Arc<Data>) -> Result<Arc<Data>, DataError>,
    ) -> Result<Boxes, DataError> {
        let mut by_label = BTreeMap::new();
        for label in self.labels().chain(other.labels()) {
            let both = content(self.content(label), other.content(label))?;
            by_label.insert(label.clone(), both);
        }
        Ok(Boxes::new(by_label, content(&self.others, &other.others)?))
    }

    /// Every content: of each label listed, and of the labels that are not.
    pub(super) fn contents(&self) -> impl Iterator<Item = &Arc<Data>> {
        self.by_label.values().chain(std::iter::once(&self.others))
    }

    /// The same boxes with every content changed by `change`.
    pub(super) fn mapped(&self, mut change: impl FnMut(&Data) -> Data) -> Boxes {
        let by_label = self.by_label.iter();
        let by_label = by_label.map(|(label, content)| (label.clone(), Arc::new(change(content))));
        Boxes::new(by_label.collect(), Arc::new(change(&self.others)))
    }
}

impl Atoms {
    pub fn nothing() -> Self {
        Atoms {
            leaves: LeafSet::nothing(),
            boxes: Boxes::none(),
        }
    }

    pub fn leaves(leaves: LeafSet) -> Self {
        Atoms {
            leaves,
            boxes: Boxes::none(),
        }
    }

    /// The boxes labelled `label` that hold a tuple of `content`.
    pub fn boxed(label: Label, content: Data) -> Self {
        let by_label = BTreeMap::from([(label, Arc::new(content))]);
        Atoms {
            leaves: LeafSet::nothing(),
            boxes: Boxes::new(by_label, Boxes::none().others),
        }
    }

    /// The boxes with any label that hold a tuple of `content`.
    pub fn any_box(content: Data) -> Self {
        Atoms {
            leaves: LeafSet::nothing(),
            boxes: Boxes::new(BTreeMap::new(), Arc::new(content)),
        }
    }

    /// Whether no atom is written. A box whose content turns out empty is not seen here.
    pub fn is_nothing(&self) -> bool {
        self.leaves.is_nothing() && self.boxes.is_nothing()
    }

    pub fn union(&self, other: &Atoms) -> Atoms {
        if other.is_nothing() {
            return self.clone();
        }
        if self.is_nothing() {
            return other.clone();
        }
        // What two boxes of one label hold is summed; a side that holds nothing adds nothing,
        // so nested data is not walked where only one side has it.
        let summed = |mine: &Arc<Data>, theirs: &Arc<Data>| {
            Ok(match (mine.is_nothing(), theirs.is_nothing()) {
                (_, true) => mine.clone(),
                (true, _) => theirs.clone(),
                _ if Arc::ptr_eq(mine, theirs) => mine.clone(),
                _ => Arc::new(crate::deep::deep(|| mine.sum(theirs))),
            })
        };
        let boxes = self.boxes.combined(&other.boxes, summed);
        Atoms {
            leaves: self.leaves.union(&other.leaves),
            // `sum` cannot fail, so neither can this.
            boxes: boxes.unwrap_or_else(|_| self.boxes.clone()),
        }
    }

    /// What the boxes may hold, taken out; the set is left with boxes that hold nothing.
    pub(super) fn take_contents(&mut self, into: &mut Vec<Arc<Data>>) {
        into.extend(std::mem::take(&mut self.boxes.by_label).into_values());
        let nothing = Arc::new(Data::nothing());
        into.push(std::mem::replace(&mut self.boxes.others, nothing));
    }

    /// Whether `holds` is true of what every box may hold.
    pub(super) fn contents_all(&self, holds: impl Fn(&Data) -> bool) -> bool {
        self.boxes.contents().all(|content| holds(content))
    }

    /// The parts of the set that are told apart at once: each leaf of finitely many, else the
    /// leaves together; the boxes of each label; the boxes of every other label.
    pub(super) fn parts(&self) -> Vec<Atoms> {
        let mut parts = Vec::new();
        match self.leaves.finite() {
            Some(leaves) if leaves.len() <= MAX_PARTS => {
                parts.extend(leaves.iter().map(|leaf| Atoms::leaves(LeafSet::one(leaf))));
            }
            _ if !self.leaves.is_nothing() => parts.push(Atoms::leaves(self.leaves.clone())),
            _ => {}
        }
        for label in self.boxes.labels() {
            let content = self.boxes.content(label);
            if !content.is_nothing() {
                parts.push(Atoms::boxed(label.clone(), content.as_ref().clone()));
            }
        }
        if !self.boxes.others().is_nothing() {
            let listed = self
                .boxes
                .labels()
                .map(|label| (label.clone(), Arc::new(Data::nothing())));
            let others = Boxes::new(listed.collect(), self.boxes.others().clone());
            parts.push(Atoms {
                leaves: LeafSet::nothing(),
                boxes: others,
            });
        }
        parts
    }

    /// The leaves of the set, and its sets of boxes that hold something: each label listed
    /// with what its boxes hold, and `None` with what the boxes of every other label hold.
    pub fn leaves_and_boxes(&self) -> (LeafSet, Vec<(Option<Label>, Data)>) {
        let listed = self
            .boxes
            .labels()
            .map(|label| (Some(label.clone()), self.boxes.content(label)));
        let others = std::iter::once((None, self.boxes.others()));
        let holding = listed
            .chain(others)
            .filter(|(_, content)| !content.is_nothing());
        (
            self.leaves.clone(),
            holding
                .map(|(label, content)| (label, content.as_ref().clone()))
                .collect(),
        )
    }

    /// The same atoms with what every box holds changed by `change`.
    pub(super) fn with_contents(&self, change: impl FnMut(&Data) -> Data) -> Atoms {
        Atoms {
            leaves: self.leaves.clone(),
            boxes: self.boxes.mapped(change),
        }
    }
}
