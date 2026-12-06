//! Sets of leaves, closed under union, meet and complement, so that "every leaf of this set is
//! in that one" is decided exactly. A set is, on each level and for each kind of leaf, a finite
//! set or all but a finite set; on all but finitely many levels it is all of a kind or none.
//! Knows nothing of boxes.

use std::collections::{BTreeMap, BTreeSet};

use super::leaf::{Kind, Leaf, Level, Token};

/// The leaves of one kind on one level: a finite set, or all but a finite set.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum Cut {
    Only(BTreeSet<Token>),
    AllBut(BTreeSet<Token>),
}

impl Cut {
    fn filled(all: bool) -> Self {
        if all {
            Cut::AllBut(BTreeSet::new())
        } else {
            Cut::Only(BTreeSet::new())
        }
    }

    fn is_nothing(&self) -> bool {
        matches!(self, Cut::Only(tokens) if tokens.is_empty())
    }

    fn contains(&self, token: &Token) -> bool {
        match self {
            Cut::Only(tokens) => tokens.contains(token),
            Cut::AllBut(tokens) => !tokens.contains(token),
        }
    }

    fn union(&self, other: &Cut) -> Cut {
        match (self, other) {
            (Cut::Only(a), Cut::Only(b)) => Cut::Only(a | b),
            (Cut::Only(a), Cut::AllBut(b)) | (Cut::AllBut(b), Cut::Only(a)) => Cut::AllBut(b - a),
            (Cut::AllBut(a), Cut::AllBut(b)) => Cut::AllBut(a & b),
        }
    }

    fn meet(&self, other: &Cut) -> Cut {
        match (self, other) {
            (Cut::Only(a), Cut::Only(b)) => Cut::Only(a & b),
            (Cut::Only(a), Cut::AllBut(b)) | (Cut::AllBut(b), Cut::Only(a)) => Cut::Only(a - b),
            (Cut::AllBut(a), Cut::AllBut(b)) => Cut::AllBut(a | b),
        }
    }

    fn complement(&self) -> Cut {
        match self {
            Cut::Only(tokens) => Cut::AllBut(tokens.clone()),
            Cut::AllBut(tokens) => Cut::Only(tokens.clone()),
        }
    }
}

/// The leaves of one level, by kind.
type OneLevel = [Cut; 4];

/// A set of leaves.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LeafSet {
    /// The levels that differ from `elsewhere`.
    levels: BTreeMap<Level, OneLevel>,
    /// On every other level: all leaves of a kind, or none.
    elsewhere: [bool; 4],
}

/// What a set of leaves is, as far as it has a short name: for printing.
#[derive(Clone, PartialEq, Debug)]
pub enum Described {
    /// Finitely many leaves.
    Leaves(Vec<Leaf>),
    /// All leaves of these kinds on one level, and nothing else.
    Kinds(Vec<Kind>, Level),
    /// Every leaf.
    Every,
    /// Anything else.
    Other,
}

impl LeafSet {
    pub fn nothing() -> Self {
        LeafSet {
            levels: BTreeMap::new(),
            elsewhere: [false; 4],
        }
    }

    /// Every leaf, on every level.
    pub fn every() -> Self {
        LeafSet {
            levels: BTreeMap::new(),
            elsewhere: [true; 4],
        }
    }

    pub fn one(leaf: &Leaf) -> Self {
        let mut level = Self::no_level();
        level[leaf.token.kind().index()] = Cut::Only(BTreeSet::from([leaf.token.clone()]));
        LeafSet {
            levels: BTreeMap::from([(leaf.level, level)]),
            elsewhere: [false; 4],
        }
    }

    /// Every leaf of the kinds `kinds` on `level`.
    pub fn kinds(kinds: &[Kind], level: Level) -> Self {
        let mut cuts = Self::no_level();
        for kind in kinds {
            cuts[kind.index()] = Cut::filled(true);
        }
        LeafSet {
            levels: BTreeMap::from([(level, cuts)]),
            elsewhere: [false; 4],
        }
        .normal()
    }

    /// Every leaf on `level`.
    pub fn on(level: Level) -> Self {
        Self::kinds(&Kind::ALL, level)
    }

    fn no_level() -> OneLevel {
        std::array::from_fn(|_| Cut::filled(false))
    }

    fn at(&self, level: Level) -> OneLevel {
        match self.levels.get(&level) {
            Some(cuts) => cuts.clone(),
            None => self.elsewhere.map(Cut::filled),
        }
    }

    /// The same set with no level listed that says what `elsewhere` says.
    fn normal(mut self) -> Self {
        let elsewhere = self.elsewhere.map(Cut::filled);
        self.levels.retain(|_, cuts| *cuts != elsewhere);
        self
    }

    fn combined(
        &self,
        other: &LeafSet,
        cut: impl Fn(&Cut, &Cut) -> Cut,
        flag: impl Fn(bool, bool) -> bool,
    ) -> LeafSet {
        let levels = self.levels.keys().chain(other.levels.keys()).copied();
        let levels = levels
            .map(|level| {
                let (mine, theirs) = (self.at(level), other.at(level));
                (
                    level,
                    std::array::from_fn(|kind| cut(&mine[kind], &theirs[kind])),
                )
            })
            .collect();
        let elsewhere =
            std::array::from_fn(|kind| flag(self.elsewhere[kind], other.elsewhere[kind]));
        LeafSet { levels, elsewhere }.normal()
    }

    pub fn union(&self, other: &LeafSet) -> LeafSet {
        self.combined(other, Cut::union, |a, b| a || b)
    }

    pub fn meet(&self, other: &LeafSet) -> LeafSet {
        self.combined(other, Cut::meet, |a, b| a && b)
    }

    pub fn complement(&self) -> LeafSet {
        let levels = self
            .levels
            .iter()
            .map(|(level, cuts)| (*level, cuts.each_ref().map(Cut::complement)));
        LeafSet {
            levels: levels.collect(),
            elsewhere: self.elsewhere.map(|all| !all),
        }
    }

    pub fn is_nothing(&self) -> bool {
        self.levels.is_empty() && self.elsewhere == [false; 4]
    }

    pub fn contains(&self, leaf: &Leaf) -> bool {
        self.at(leaf.level)[leaf.token.kind().index()].contains(&leaf.token)
    }

    /// Whether every leaf of this set is in `other`. Exact.
    pub fn within(&self, other: &LeafSet) -> bool {
        self.meet(&other.complement()).is_nothing()
    }

    /// The set with every leaf moved `by` levels.
    pub fn shifted(&self, by: Level) -> LeafSet {
        let levels = self
            .levels
            .iter()
            .map(|(level, cuts)| (level + by, cuts.clone()));
        LeafSet {
            levels: levels.collect(),
            elsewhere: self.elsewhere,
        }
    }

    /// The leaves of the set when there are finitely many.
    pub fn finite(&self) -> Option<Vec<Leaf>> {
        if self.elsewhere != [false; 4] {
            return None;
        }
        let mut leaves = Vec::new();
        for (level, cuts) in &self.levels {
            for cut in cuts {
                let Cut::Only(tokens) = cut else { return None };
                leaves.extend(tokens.iter().map(|token| Leaf::new(token.clone(), *level)));
            }
        }
        Some(leaves)
    }

    pub fn described(&self) -> Described {
        if *self == LeafSet::every() {
            return Described::Every;
        }
        if let Some(leaves) = self.finite() {
            return Described::Leaves(leaves);
        }
        let mut levels = self.levels.iter();
        let (Some((level, cuts)), None, [false, false, false, false]) =
            (levels.next(), levels.next(), self.elsewhere)
        else {
            return Described::Other;
        };
        let all = Cut::filled(true);
        if cuts.iter().any(|cut| *cut != all && !cut.is_nothing()) {
            return Described::Other;
        }
        let kinds = Kind::ALL
            .into_iter()
            .filter(|kind| cuts[kind.index()] == all);
        Described::Kinds(kinds.collect(), *level)
    }
}
