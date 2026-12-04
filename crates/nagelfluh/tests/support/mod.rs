//! The reference for the kernel's tests: the set model of `Nagelfluh.lean` sections 1 to 5 and
//! 7, a term as a finite set of words. The semiring is generic over the letter; `Letter` is the
//! nesting letter of the model. Calls nothing in the kernel (`read.rs` reads kernel terms).

#![allow(dead_code)]

use std::collections::BTreeSet;

pub mod read;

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

/// A letter of the model: a base atom at a level (a name, a number by its bits, a text), or a
/// box around a word.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Letter {
    Name(String, u32),
    Number(u64, u32),
    Text(String, u32),
    Box(Vec<Letter>),
}

/// One level up, inside boxes too (`Letter.lift`).
pub fn up(letter: &Letter) -> Letter {
    match letter {
        Letter::Name(n, level) => Letter::Name(n.clone(), level + 1),
        Letter::Number(v, level) => Letter::Number(*v, level + 1),
        Letter::Text(t, level) => Letter::Text(t.clone(), level + 1),
        Letter::Box(word) => Letter::Box(word.iter().map(up).collect()),
    }
}

/// `{a}`: one box letter per word (`box`).
pub fn boxed(a: &Lang<Letter>) -> Lang<Letter> {
    a.iter().map(|w| vec![Letter::Box(w.clone())]).collect()
}

/// `t.i`: the letter at position `i` of each word that has one (`proj`).
pub fn proj(i: usize, t: &Lang<Letter>) -> Lang<Letter> {
    t.iter()
        .filter_map(|w| w.get(i))
        .map(|l| vec![l.clone()])
        .collect()
}

/// `t.l`: the rest of every box letter that starts with the name `l` at any level (`get`).
pub fn get(l: &str, t: &Lang<Letter>) -> Lang<Letter> {
    let mut words = Lang::new();
    for word in t {
        for letter in word {
            if let Letter::Box(content) = letter
                && let Some((Letter::Name(name, _), rest)) = content.split_first()
                && name == l
            {
                words.insert(rest.to_vec());
            }
        }
    }
    words
}
