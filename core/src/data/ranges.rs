//! Sets of numbers of one kind, as runs: every number of the kind from a first to a last, in
//! the order of numbers. Closed under union, meet and complement, and each set is written in
//! one way only, so that two sets are the same set exactly when they are equal. Knows nothing
//! of levels, names or texts.

/// The largest magnitude below which a number can have a fraction.
const FRACTIONS_END: f64 = 4_503_599_627_370_496.0;

/// A number as it stands in the order of numbers: smaller numbers have smaller places. The
/// order is that of `f64::total_cmp`, so `-0` is before `0`.
fn place(bits: u64) -> u64 {
    if bits >> 63 == 1 {
        !bits
    } else {
        bits | (1 << 63)
    }
}

/// The number at a place.
fn number(place: u64) -> f64 {
    f64::from_bits(if place >> 63 == 1 {
        place & !(1 << 63)
    } else {
        !place
    })
}

fn place_of(value: f64) -> u64 {
    place(value.to_bits())
}

fn is_whole(value: f64) -> bool {
    value.is_finite() && value.fract() == 0.0
}

/// The first number of the kind at or after a place.
fn first_from(whole: bool, at: u64) -> Option<u64> {
    let value = number(at);
    if is_whole(value) == whole {
        return Some(at);
    }
    if whole {
        // Not finite, or with a fraction: the next whole number, when there is one.
        return if at <= place_of(f64::NEG_INFINITY) {
            Some(place_of(-f64::MAX))
        } else if at >= place_of(f64::INFINITY) {
            None
        } else {
            Some(place_of(value.ceil()))
        };
    }
    // A whole number: the next number with a fraction, or past the largest of them, infinity.
    Some(if value == 0.0 {
        place_of(f64::from_bits(1))
    } else if value >= FRACTIONS_END {
        place_of(f64::INFINITY)
    } else if value < -FRACTIONS_END {
        place_of(-FRACTIONS_END) + 1
    } else {
        at + 1
    })
}

/// The last number of the kind at or before a place.
fn last_until(whole: bool, at: u64) -> Option<u64> {
    let value = number(at);
    if is_whole(value) == whole {
        return Some(at);
    }
    if whole {
        return if at >= place_of(f64::INFINITY) {
            Some(place_of(f64::MAX))
        } else if at <= place_of(f64::NEG_INFINITY) {
            None
        } else {
            Some(place_of(value.floor()))
        };
    }
    Some(if value == 0.0 {
        place_of(-f64::from_bits(1))
    } else if value <= -FRACTIONS_END {
        place_of(f64::NEG_INFINITY)
    } else if value > FRACTIONS_END {
        place_of(FRACTIONS_END) - 1
    } else {
        at - 1
    })
}

/// A set of numbers of one kind.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(super) struct Numbers {
    /// Whether these are the whole numbers; otherwise the others.
    whole: bool,
    /// The runs, by the places of their first and last number, in order; between two runs
    /// there is a number of the kind.
    runs: Vec<(u64, u64)>,
}

impl Numbers {
    /// The runs written in the one way: each from a number of the kind to one, in order, and
    /// two with no number of the kind between them as one.
    fn of_runs(whole: bool, runs: impl IntoIterator<Item = (u64, u64)>) -> Numbers {
        let mut kept: Vec<(u64, u64)> = runs
            .into_iter()
            .filter_map(|(first, last)| Some((first_from(whole, first)?, last_until(whole, last)?)))
            .filter(|(first, last)| first <= last)
            .collect();
        kept.sort_unstable();
        let mut merged: Vec<(u64, u64)> = Vec::new();
        for (first, last) in kept {
            match merged.last_mut() {
                Some((_, before)) if touches(whole, *before, first) => *before = last.max(*before),
                _ => merged.push((first, last)),
            }
        }
        Numbers {
            whole,
            runs: merged,
        }
    }

    pub(super) fn filled(whole: bool, all: bool) -> Numbers {
        let runs = all.then_some((0, u64::MAX));
        Numbers::of_runs(whole, runs)
    }

    /// The set of the one number with these bits, when it is of the kind.
    pub(super) fn one(whole: bool, bits: u64) -> Numbers {
        Numbers::of_runs(whole, [(place(bits), place(bits))])
    }

    /// The finite numbers of the kind after every number with these bits, or before it.
    pub(super) fn beyond(whole: bool, bits: u64, after: bool) -> Numbers {
        let run = if after {
            place(bits)
                .checked_add(1)
                .map(|first| (first, place_of(f64::MAX)))
        } else {
            place(bits)
                .checked_sub(1)
                .map(|last| (place_of(-f64::MAX), last))
        };
        Numbers::of_runs(whole, run)
    }

    pub(super) fn contains(&self, bits: u64) -> bool {
        let at = place(bits);
        self.runs
            .iter()
            .any(|(first, last)| *first <= at && at <= *last)
    }

    pub(super) fn union(&self, other: &Numbers) -> Numbers {
        Numbers::of_runs(self.whole, self.runs.iter().chain(&other.runs).copied())
    }

    pub(super) fn meet(&self, other: &Numbers) -> Numbers {
        let shared = self.runs.iter().flat_map(|(first, last)| {
            let within = other.runs.iter();
            within.map(move |(from, to)| (*first.max(from), *last.min(to)))
        });
        Numbers::of_runs(self.whole, shared)
    }

    pub(super) fn complement(&self) -> Numbers {
        let mut gaps = Vec::new();
        let mut from = Some(0);
        for (first, last) in &self.runs {
            if let (Some(from), Some(until)) = (from, first.checked_sub(1)) {
                gaps.push((from, until));
            }
            from = last.checked_add(1);
        }
        gaps.extend(from.map(|from| (from, u64::MAX)));
        Numbers::of_runs(self.whole, gaps)
    }

    /// The bits of the numbers of the set, when they are at most `limit`.
    pub(super) fn few(&self, limit: usize) -> Option<Vec<u64>> {
        let mut found = Vec::new();
        for (first, last) in &self.runs {
            let mut at = Some(*first);
            while let Some(here) = at.filter(|here| here <= last) {
                if found.len() == limit {
                    return None;
                }
                found.push(number(here).to_bits());
                at = here
                    .checked_add(1)
                    .and_then(|next| first_from(self.whole, next));
            }
        }
        Some(found)
    }

    /// The bits of the first and of the last number of the set, leaving out what is not a
    /// number: it is neither before nor after any.
    pub(super) fn ends(&self) -> Option<(u64, u64)> {
        let (least, most) = (place_of(f64::NEG_INFINITY), place_of(f64::INFINITY));
        let runs = self.runs.iter();
        let mut numbers = runs
            .map(|(first, last)| (*first.max(&least), *last.min(&most)))
            .filter(|(first, last)| first <= last);
        let (first, mut last) = numbers.next()?;
        last = numbers.next_back().map_or(last, |(_, last)| last);
        Some((number(first).to_bits(), number(last).to_bits()))
    }

    /// The set as one run, by the bits of its ends, when it is one.
    pub(super) fn one_run(&self) -> Option<(u64, u64)> {
        match self.runs.as_slice() {
            [(first, last)] => Some((number(*first).to_bits(), number(*last).to_bits())),
            _ => None,
        }
    }
}

/// Whether no number of the kind is between a run that ends at `last` and one that starts at
/// `first`.
fn touches(whole: bool, last: u64, first: u64) -> bool {
    first <= last
        || last
            .checked_add(1)
            .and_then(|next| first_from(whole, next))
            .is_none_or(|next| next >= first)
}

/// The bits of the number next after the one with bits `bits` in the order of numbers, or
/// next before it.
pub(super) fn next(bits: u64, after: bool) -> Option<u64> {
    let at = place(bits);
    let next = if after {
        at.checked_add(1)
    } else {
        at.checked_sub(1)
    };
    next.map(|next| number(next).to_bits())
}

/// Whether the number with bits `first` is before the one with bits `second`.
pub(super) fn before(first: u64, second: u64) -> bool {
    place(first) < place(second)
}
