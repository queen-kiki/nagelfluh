//! Sets of leaves, closed under union, meet and complement, so that "every leaf of this set is
//! in that one" is decided exactly. A set is, on each level, for names and for texts a finite
//! set or all but a finite set, and for whole numbers and for the other numbers runs in the
//! order of numbers (`ranges.rs`); on all but finitely many levels it is all of a kind or
//! none. Knows nothing of boxes. Over 300 lines: the set, its three operations, and how it is
//! listed and described.

use std::collections::{BTreeMap, BTreeSet};

use super::{
    leaf::{Kind, Leaf, Level, Token},
    ranges::{Numbers, before, next},
};

/// The most numbers a set is listed as one by one; with more it is a type.
const MAX_LISTED: usize = 1024;

/// The names, or the texts, of one level: a finite set, or all but a finite set.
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

/// The leaves of one level, by kind.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
struct OneLevel {
    names: Cut,
    whole: Numbers,
    fractions: Numbers,
    texts: Cut,
}

impl OneLevel {
    /// All the leaves of each kind `all` says, and no other.
    fn filled(all: [bool; 4]) -> Self {
        OneLevel {
            names: Cut::filled(all[Kind::Name.index()]),
            whole: Numbers::filled(true, all[Kind::Whole.index()]),
            fractions: Numbers::filled(false, all[Kind::Fraction.index()]),
            texts: Cut::filled(all[Kind::Text.index()]),
        }
    }

    fn combined(
        &self,
        other: &OneLevel,
        cut: impl Fn(&Cut, &Cut) -> Cut,
        numbers: impl Fn(&Numbers, &Numbers) -> Numbers,
    ) -> OneLevel {
        OneLevel {
            names: cut(&self.names, &other.names),
            whole: numbers(&self.whole, &other.whole),
            fractions: numbers(&self.fractions, &other.fractions),
            texts: cut(&self.texts, &other.texts),
        }
    }

    fn complement(&self) -> OneLevel {
        OneLevel {
            names: self.names.complement(),
            whole: self.whole.complement(),
            fractions: self.fractions.complement(),
            texts: self.texts.complement(),
        }
    }

    fn contains(&self, token: &Token) -> bool {
        match token {
            Token::Name(_) => self.names.contains(token),
            Token::Text(_) => self.texts.contains(token),
            Token::Number(bits) => self.whole.contains(*bits) || self.fractions.contains(*bits),
        }
    }

    /// Which kinds the level holds all leaves of, when it holds all or none of each.
    fn whole_kinds(&self) -> Option<[bool; 4]> {
        let mut all = [false; 4];
        for kind in Kind::ALL {
            all[kind.index()] = true;
            let with = OneLevel::filled(all);
            all[kind.index()] = match kind {
                Kind::Name => self.names == with.names,
                Kind::Whole => self.whole == with.whole,
                Kind::Fraction => self.fractions == with.fractions,
                Kind::Text => self.texts == with.texts,
            };
        }
        (*self == OneLevel::filled(all)).then_some(all)
    }
}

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
    /// The numbers on one level after a number, before a number, or both.
    Between {
        after: Option<f64>,
        before: Option<f64>,
        level: Level,
    },
    /// Every leaf.
    Every,
    /// All leaves of some kinds on some levels, and finitely many leaves besides: `Int | #a`.
    Mixed {
        kinds: Vec<(Vec<Kind>, Level)>,
        leaves: Vec<Leaf>,
    },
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
        let mut level = OneLevel::filled([false; 4]);
        match &leaf.token {
            Token::Name(_) => level.names = Cut::Only(BTreeSet::from([leaf.token.clone()])),
            Token::Text(_) => level.texts = Cut::Only(BTreeSet::from([leaf.token.clone()])),
            Token::Number(bits) => {
                level.whole = Numbers::one(true, *bits);
                level.fractions = Numbers::one(false, *bits);
            }
        }
        LeafSet {
            levels: BTreeMap::from([(leaf.level, level)]),
            elsewhere: [false; 4],
        }
    }

    /// Every leaf of the kinds `kinds` on `level`.
    pub fn kinds(kinds: &[Kind], level: Level) -> Self {
        let mut all = [false; 4];
        for kind in kinds {
            all[kind.index()] = true;
        }
        LeafSet {
            levels: BTreeMap::from([(level, OneLevel::filled(all))]),
            elsewhere: [false; 4],
        }
        .normal()
    }

    /// Every leaf of the kinds `kinds`, on every level.
    pub fn kinds_on_every_level(kinds: &[Kind]) -> Self {
        let mut all = [false; 4];
        for kind in kinds {
            all[kind.index()] = true;
        }
        LeafSet {
            levels: BTreeMap::new(),
            elsewhere: all,
        }
    }

    /// Every leaf on `level`.
    pub fn on(level: Level) -> Self {
        Self::kinds(&Kind::ALL, level)
    }

    /// The finite numbers on `level` after `after`, before `before`, or both.
    pub fn between(after: Option<f64>, before: Option<f64>, level: Level) -> Self {
        let mut numbers = OneLevel::filled([false, true, true, false]);
        for (bound, is_after) in [(after, true), (before, false)] {
            let Some(bound) = bound else { continue };
            // Nothing is after or before what is not a number; `0` and `-0` are one number.
            if bound.is_nan() {
                return LeafSet::nothing();
            }
            let bound = match (bound == 0.0, is_after) {
                (true, true) => 0.0,
                (true, false) => -0.0,
                (false, _) => bound,
            };
            let beyond = OneLevel {
                whole: Numbers::beyond(true, bound.to_bits(), is_after),
                fractions: Numbers::beyond(false, bound.to_bits(), is_after),
                ..OneLevel::filled([false; 4])
            };
            numbers = numbers.combined(&beyond, Cut::meet, Numbers::meet);
        }
        LeafSet {
            levels: BTreeMap::from([(level, numbers)]),
            elsewhere: [false; 4],
        }
        .normal()
    }

    /// The numbers after some number of the set, on its level, or before some number of it:
    /// after the first of them, or before the last.
    pub fn beyond(&self, after: bool) -> LeafSet {
        let mut all = LeafSet::nothing();
        for (level, leaves) in &self.levels {
            let ends = [leaves.whole.ends(), leaves.fractions.ends()];
            let bound = ends
                .into_iter()
                .flatten()
                .map(|(first, last)| if after { first } else { last });
            let bound = bound.reduce(|a, b| if before(a, b) == after { a } else { b });
            if let Some(bits) = bound {
                let bound = Some(f64::from_bits(bits));
                let (after, before) = if after { (bound, None) } else { (None, bound) };
                all = all.union(&LeafSet::between(after, before, *level));
            }
        }
        // Where the set holds every number of a level, what is beyond one of them is every
        // number again, as near as a type says it.
        let mut elsewhere = [false; 4];
        for kind in [Kind::Whole, Kind::Fraction] {
            let some =
                self.elsewhere[Kind::Whole.index()] || self.elsewhere[Kind::Fraction.index()];
            elsewhere[kind.index()] = some;
        }
        let rest = LeafSet {
            levels: self
                .levels
                .keys()
                .map(|level| (*level, OneLevel::filled([false; 4])))
                .collect(),
            elsewhere,
        };
        all.union(&rest.normal())
    }

    fn at(&self, level: Level) -> OneLevel {
        match self.levels.get(&level) {
            Some(leaves) => leaves.clone(),
            None => OneLevel::filled(self.elsewhere),
        }
    }

    /// The same set with no level listed that says what `elsewhere` says.
    fn normal(mut self) -> Self {
        let elsewhere = OneLevel::filled(self.elsewhere);
        self.levels.retain(|_, leaves| *leaves != elsewhere);
        self
    }

    fn combined(
        &self,
        other: &LeafSet,
        cut: impl Fn(&Cut, &Cut) -> Cut,
        numbers: impl Fn(&Numbers, &Numbers) -> Numbers,
        flag: impl Fn(bool, bool) -> bool,
    ) -> LeafSet {
        let levels = self.levels.keys().chain(other.levels.keys()).copied();
        let levels = levels
            .map(|level| {
                let (mine, theirs) = (self.at(level), other.at(level));
                (level, mine.combined(&theirs, &cut, &numbers))
            })
            .collect();
        let elsewhere =
            std::array::from_fn(|kind| flag(self.elsewhere[kind], other.elsewhere[kind]));
        LeafSet { levels, elsewhere }.normal()
    }

    pub fn union(&self, other: &LeafSet) -> LeafSet {
        self.combined(other, Cut::union, Numbers::union, |a, b| a || b)
    }

    pub fn meet(&self, other: &LeafSet) -> LeafSet {
        self.combined(other, Cut::meet, Numbers::meet, |a, b| a && b)
    }

    pub fn complement(&self) -> LeafSet {
        let levels = self
            .levels
            .iter()
            .map(|(level, leaves)| (*level, leaves.complement()));
        LeafSet {
            levels: levels.collect(),
            elsewhere: self.elsewhere.map(|all| !all),
        }
    }

    pub fn is_nothing(&self) -> bool {
        self.levels.is_empty() && self.elsewhere == [false; 4]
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
            .map(|(level, leaves)| (level + by, leaves.clone()));
        LeafSet {
            levels: levels.collect(),
            elsewhere: self.elsewhere,
        }
    }

    /// The leaves of the set when there are finitely many, and few numbers.
    pub fn finite(&self) -> Option<Vec<Leaf>> {
        if self.elsewhere != [false; 4] {
            return None;
        }
        let mut leaves = Vec::new();
        for (level, here) in &self.levels {
            let (Cut::Only(names), Cut::Only(texts)) = (&here.names, &here.texts) else {
                return None;
            };
            let numbers = [here.whole.few(MAX_LISTED)?, here.fractions.few(MAX_LISTED)?];
            let numbers = numbers.into_iter().flatten().map(Token::Number);
            let tokens = names.iter().cloned().chain(numbers);
            let tokens = tokens.chain(texts.iter().cloned());
            leaves.extend(tokens.map(|token| Leaf::new(token, *level)));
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
        let (Some((level, leaves)), None, [false, false, false, false]) =
            (levels.next(), levels.next(), self.elsewhere)
        else {
            return self.described_mixed().unwrap_or(Described::Other);
        };
        if let Some(all) = leaves.whole_kinds() {
            let kinds = Kind::ALL.into_iter().filter(|kind| all[kind.index()]);
            return Described::Kinds(kinds.collect(), *level);
        }
        match self.described_between(leaves, *level) {
            Described::Other => self.described_mixed().unwrap_or(Described::Other),
            between => between,
        }
    }

    /// The set as whole kinds on some levels and finitely many leaves besides, when it is that:
    /// each kind on each level all there, none, or a few.
    fn described_mixed(&self) -> Option<Described> {
        if self.elsewhere != [false; 4] {
            return None;
        }
        let mut kinds = Vec::new();
        let mut leaves = Vec::new();
        for (level, here) in &self.levels {
            let mut whole = Vec::new();
            for (kind, cut) in [(Kind::Name, &here.names), (Kind::Text, &here.texts)] {
                match cut {
                    Cut::AllBut(none) if none.is_empty() => whole.push(kind),
                    Cut::Only(few) => {
                        leaves.extend(few.iter().map(|token| Leaf::new(token.clone(), *level)))
                    }
                    Cut::AllBut(_) => return None,
                }
            }
            let numbers = [
                (Kind::Whole, &here.whole, true),
                (Kind::Fraction, &here.fractions, false),
            ];
            for (kind, numbers, whole_numbers) in numbers {
                if *numbers == Numbers::filled(whole_numbers, true) {
                    whole.push(kind);
                } else {
                    let few = numbers.few(MAX_LISTED)?;
                    let tokens = few.into_iter().map(Token::Number);
                    leaves.extend(tokens.map(|token| Leaf::new(token, *level)));
                }
            }
            if !whole.is_empty() {
                kinds.push((whole, *level));
            }
        }
        Some(Described::Mixed { kinds, leaves })
    }

    /// The numbers after a number or before one, when the set is that.
    fn described_between(&self, leaves: &OneLevel, level: Level) -> Described {
        let (Some((first, last)), Some((first_fraction, last_fraction))) =
            (leaves.whole.one_run(), leaves.fractions.one_run())
        else {
            return Described::Other;
        };
        // The number just before the first of the set, and the one just after its last.
        let first = if before(first, first_fraction) {
            first
        } else {
            first_fraction
        };
        let last = if before(last, last_fraction) {
            last_fraction
        } else {
            last
        };
        let unbounded = |bits: u64| f64::from_bits(bits).abs() == f64::MAX;
        let bound = |bits: u64, after: bool| {
            let beside = next(bits, after).filter(|_| !unbounded(bits));
            beside.map(f64::from_bits)
        };
        let (after, before) = (bound(first, false), bound(last, true));
        if after.is_none() && before.is_none() || *self != LeafSet::between(after, before, level) {
            return Described::Other;
        }
        Described::Between {
            after,
            before,
            level,
        }
    }
}
