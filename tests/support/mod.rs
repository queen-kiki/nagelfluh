//! The reference for the kernel's tests: the set model of `Nagelfluh.lean` sections 1 to 5 and
//! 7, a term as a finite set of words; programs and function values in `program.rs`. The
//! semiring is generic over the letter; `Letter` is the nesting letter of the model. Calls
//! nothing in the kernel (`read.rs` reads kernel terms, `generate.rs` and `native.rs` build
//! fixtures).

#![allow(dead_code)]

use std::collections::BTreeSet;

pub mod beside;
pub mod generate;
pub mod native;
pub mod program;
pub mod read;

/// The result of a kernel operation in a property. A size bound or budget met is no
/// counterexample, the kernel declining a case too large: the case is rejected, so proptest
/// draws another and the property says nothing about it. Any other error fails the case.
pub fn outcome<T, E: Into<nagelfluh::kernel::EvalError>>(
    result: Result<T, E>,
) -> Result<T, proptest::test_runner::TestCaseError> {
    use nagelfluh::kernel::{AlgebraError, EvalError};
    use proptest::test_runner::TestCaseError;
    result.map_err(|error| match error.into() {
        error @ (EvalError::Algebra(AlgebraError::TooManyAlternatives { .. })
        | EvalError::DidNotFinish { .. }
        | EvalError::TooManyPieces { .. }) => TestCaseError::reject(error.to_string()),
        error => TestCaseError::fail(error.to_string()),
    })
}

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
    /// `Univ n`: a pattern, not a letter of any tuple. It stands for every run of letters on
    /// level n + 1 and is read only by `within_patterns`.
    Univ(u32),
    /// A function value of the reference interpreter (`program.rs`).
    Fun(Box<program::Function>),
}

/// One level up, inside boxes too (`Letter.lift`).
pub fn up(letter: &Letter) -> Letter {
    match letter {
        Letter::Name(n, level) => Letter::Name(n.clone(), level + 1),
        Letter::Number(v, level) => Letter::Number(*v, level + 1),
        Letter::Text(t, level) => Letter::Text(t.clone(), level + 1),
        Letter::Box(word) => Letter::Box(word.iter().map(up).collect()),
        Letter::Univ(n) => Letter::Univ(n + 1),
        Letter::Fun(function) => Letter::Fun(Box::new(function.lifted())),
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

/// The name the universes' runs are made of in `expand`; no test writes it.
const FRESH: &str = "fresh";
/// Lengths of the runs a universe stands for in `expand`. Only a universe on the wider side can
/// match a run of `FRESH`, and one that matches a run of one matches any run, so 0 to 2 suffice.
const RUN_LENGTHS: [usize; 3] = [0, 1, 2];

/// Whether a concrete letter is on level `n` (`Letter.isLevel`); an empty box is on every level.
pub fn on_level(letter: &Letter, n: u32) -> bool {
    match letter {
        Letter::Name(_, k) | Letter::Number(_, k) | Letter::Text(_, k) => *k == n,
        Letter::Box(word) => word.iter().all(|l| on_level(l, n)),
        Letter::Univ(k) => k + 1 == n,
        Letter::Fun(_) => false,
    }
}

/// The concrete words a pattern word stands for, with each universe `Univ k` replaced by runs
/// of `FRESH` on level k + 1 of every length in `RUN_LENGTHS`, inside boxes too.
pub fn expand(pattern: &[Letter]) -> Lang<Letter> {
    let mut words = one();
    for letter in pattern {
        let choices: Lang<Letter> = match letter {
            Letter::Univ(k) => RUN_LENGTHS
                .iter()
                .map(|&n| vec![Letter::Name(FRESH.into(), k + 1); n])
                .collect(),
            Letter::Box(content) => boxed(&expand(content)),
            other => letters(std::slice::from_ref(other)),
        };
        words = tup(&words, &choices);
    }
    words
}

/// Whether the pattern word `pattern` stands for the concrete word `word`, by trying every
/// division of `word` among the letters of `pattern`.
pub fn matches(pattern: &[Letter], word: &[Letter]) -> bool {
    match pattern.split_first() {
        None => word.is_empty(),
        Some((Letter::Univ(k), rest)) => (0..=word.len())
            .any(|j| word[..j].iter().all(|l| on_level(l, k + 1)) && matches(rest, &word[j..])),
        Some((Letter::Box(content), rest)) => match word.split_first() {
            Some((Letter::Box(inside), tail)) => matches(content, inside) && matches(rest, tail),
            _ => false,
        },
        Some((Letter::Fun(wider), rest)) => match word.split_first() {
            Some((Letter::Fun(narrower), tail)) => {
                (wider == narrower || wider.holds(narrower)) && matches(rest, tail)
            }
            _ => false,
        },
        Some((letter, rest)) => word.first() == Some(letter) && matches(rest, &word[1..]),
    }
}

/// `a within b` for sets of pattern words: every concrete word of `a` is one of `b`.
pub fn within_patterns(a: &Lang<Letter>, b: &Lang<Letter>) -> bool {
    a.iter()
        .flat_map(|p| expand(p))
        .all(|word| b.iter().any(|w| matches(w, &word)))
}

/// Every letter of every concrete word of `e` is on level `n`.
pub fn all_on_level(e: &Lang<Letter>, n: u32) -> bool {
    e.iter()
        .flat_map(|p| expand(p))
        .all(|word| word.iter().all(|l| on_level(l, n)))
}
