//! The reference for the kernel's tests: the set model of `Nagelfluh.lean` sections 1 to 4, a
//! term as a finite set of words over letters of the test's choosing. Calls nothing in the
//! kernel.

#![allow(dead_code)]

use std::collections::BTreeSet;

/// What a term means: the set of its words.
pub type Lang<L> = BTreeSet<Vec<L>>;

/// `!`
pub fn zero<L: Ord>() -> Lang<L> {
    Lang::new()
}

/// `()`
pub fn one<L: Ord>() -> Lang<L> {
    Lang::from([Vec::new()])
}

/// The one-letter words, one per letter.
pub fn letters<L: Ord + Clone>(letters: &[L]) -> Lang<L> {
    letters.iter().map(|l| vec![l.clone()]).collect()
}

/// `a | b`: the union.
pub fn sum<L: Ord + Clone>(a: &Lang<L>, b: &Lang<L>) -> Lang<L> {
    a.union(b).cloned().collect()
}

/// `a, b`: every concatenation `u ++ v`.
pub fn tup<L: Ord + Clone>(a: &Lang<L>, b: &Lang<L>) -> Lang<L> {
    let mut words = Lang::new();
    for u in a {
        for v in b {
            words.insert(u.iter().chain(v).cloned().collect());
        }
    }
    words
}

/// `lift a`: every letter of every word through `up`.
pub fn lift<L: Ord + Clone>(a: &Lang<L>, up: impl Fn(&L) -> L) -> Lang<L> {
    a.iter().map(|w| w.iter().map(&up).collect()).collect()
}

/// `a within b`: inclusion.
pub fn within<L: Ord>(a: &Lang<L>, b: &Lang<L>) -> bool {
    a.is_subset(b)
}
