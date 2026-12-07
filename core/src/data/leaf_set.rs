//! Sets of leaves, closed under union, meet and complement, so that "every leaf of this set is
//! in that one" is decided exactly. A set is, on each level, a finite set of names or all but a
//! finite set; on all but finitely many levels it is every name or none. Knows nothing of boxes.

use std::collections::{BTreeMap, BTreeSet};

use super::leaf::{Leaf, Level, Token};

/// The names of one level: a finite set, or all but a finite set.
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

/// A set of leaves.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LeafSet {
    /// The levels that differ from `elsewhere`.
    levels: BTreeMap<Level, Cut>,
    /// On every other level: every name, or none.
    elsewhere: bool,
}

/// What a set of leaves is, as far as it has a short name: for printing.
#[derive(Clone, PartialEq, Debug)]
pub enum Described {
    /// Finitely many leaves.
    Leaves(Vec<Leaf>),
    /// Every leaf of some levels, and finitely many leaves besides: `Leaf@1 | #a`.
    Levels {
        levels: Vec<Level>,
        leaves: Vec<Leaf>,
    },
    /// Every leaf.
    Every,
    /// Anything else.
    Other,
}

impl LeafSet {
    pub fn nothing() -> Self {
        LeafSet {
            levels: BTreeMap::new(),
            elsewhere: false,
        }
    }

    /// Every leaf, on every level.
    pub fn every() -> Self {
        LeafSet {
            levels: BTreeMap::new(),
            elsewhere: true,
        }
    }

    pub fn one(leaf: &Leaf) -> Self {
        let level = Cut::Only(BTreeSet::from([leaf.token.clone()]));
        LeafSet {
            levels: BTreeMap::from([(leaf.level, level)]),
            elsewhere: false,
        }
    }

    /// Every leaf on `level`.
    pub fn on(level: Level) -> Self {
        LeafSet {
            levels: BTreeMap::from([(level, Cut::filled(true))]),
            elsewhere: false,
        }
    }

    fn at(&self, level: Level) -> Cut {
        match self.levels.get(&level) {
            Some(names) => names.clone(),
            None => Cut::filled(self.elsewhere),
        }
    }

    /// The same set with no level listed that says what `elsewhere` says.
    fn normal(mut self) -> Self {
        let elsewhere = Cut::filled(self.elsewhere);
        self.levels.retain(|_, names| *names != elsewhere);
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
            .map(|level| (level, cut(&self.at(level), &other.at(level))))
            .collect();
        let elsewhere = flag(self.elsewhere, other.elsewhere);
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
            .map(|(level, names)| (*level, names.complement()));
        LeafSet {
            levels: levels.collect(),
            elsewhere: !self.elsewhere,
        }
    }

    pub fn is_nothing(&self) -> bool {
        self.levels.is_empty() && !self.elsewhere
    }

    pub fn contains(&self, leaf: &Leaf) -> bool {
        self.at(leaf.level).contains(&leaf.token)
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
            .map(|(level, names)| (level + by, names.clone()));
        LeafSet {
            levels: levels.collect(),
            elsewhere: self.elsewhere,
        }
    }

    /// The leaves of the set when there are finitely many.
    pub fn finite(&self) -> Option<Vec<Leaf>> {
        if self.elsewhere {
            return None;
        }
        let mut leaves = Vec::new();
        for (level, names) in &self.levels {
            let Cut::Only(names) = names else {
                return None;
            };
            leaves.extend(names.iter().map(|name| Leaf::new(name.clone(), *level)));
        }
        Some(leaves)
    }

    /// The levels the set holds every leaf of, when there are finitely many.
    pub fn whole_levels(&self) -> Vec<Level> {
        if self.elsewhere {
            return Vec::new();
        }
        let whole =
            |(level, names): (&Level, &Cut)| (*names == Cut::filled(true)).then_some(*level);
        self.levels.iter().filter_map(whole).collect()
    }

    pub fn described(&self) -> Described {
        if *self == LeafSet::every() {
            return Described::Every;
        }
        if let Some(leaves) = self.finite() {
            return Described::Leaves(leaves);
        }
        if self.elsewhere {
            return Described::Other;
        }
        let mut levels = Vec::new();
        let mut leaves = Vec::new();
        for (level, names) in &self.levels {
            match names {
                Cut::AllBut(none) if none.is_empty() => levels.push(*level),
                Cut::Only(few) => {
                    leaves.extend(few.iter().map(|name| Leaf::new(name.clone(), *level)))
                }
                Cut::AllBut(_) => return Described::Other,
            }
        }
        Described::Levels { levels, leaves }
    }
}
