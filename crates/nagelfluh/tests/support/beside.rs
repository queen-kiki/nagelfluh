//! The reference for a tuple of functions applied side by side (SPEC [9.17]), by brute force
//! over finite sets: `(f, g) X` is the union, over every pair of sets `A` of heads and `B` of
//! tails with every `a ++ b` in `X`, of `f A` concatenated with `g B`. The heads and tails are
//! those of the cuts of the words of `X` that fit the two domains. For each set `A` only the
//! largest `B` is taken (and the other way round when there are fewer tails): functions are
//! monotone, so a smaller one adds nothing. `(f, g, h)` is `f` beside `(g, h)`. Calls nothing in
//! the kernel; `X` holds concrete words, no universes.

use super::{
    Lang, Letter, lift, one,
    program::{Function, apply},
    tup, up, within_patterns, zero,
};

/// `functions[0], functions[1], ..` applied side by side to `x`; one function is applied as it is.
pub fn beside(functions: &[Lang<Letter>], x: &Lang<Letter>) -> Lang<Letter> {
    let Some((first, rest)) = functions.split_first() else {
        return zero();
    };
    if rest.is_empty() {
        return apply(first, x);
    }
    let rest_domain = rest.iter().fold(one(), |d, f| tup(&d, &domain(f)));
    let heads = cuts(x, |w, i| w[..i].to_vec(), &domain(first));
    let tails = cuts(x, |w, i| w[i..].to_vec(), &rest_domain);
    let in_x = |head: &[Letter], tail: &[Letter]| x.contains(&[head, tail].concat());
    let mut result = zero();
    for (a, b) in largest_pairs(&heads, &tails, &in_x) {
        let left = apply(first, &a);
        let right = beside(rest, &b);
        result = super::sum(&result, &tup(&left, &right));
    }
    result
}

/// The domain of a function value: the union of the domains of its words.
pub fn domain(f: &Lang<Letter>) -> Lang<Letter> {
    f.iter()
        .filter_map(|word| match word.as_slice() {
            [Letter::Fun(function)] => Some(function.domain.clone()),
            _ => None,
        })
        .fold(zero(), |d, e| super::sum(&d, &e))
}

/// The pieces `piece(w, i)` of every word `w` at every cut `i` whose lift is in `domain`.
fn cuts(
    x: &Lang<Letter>,
    piece: impl Fn(&[Letter], usize) -> Vec<Letter>,
    domain: &Lang<Letter>,
) -> Vec<Vec<Letter>> {
    let all: Lang<Letter> = x
        .iter()
        .flat_map(|w| (0..=w.len()).map(|i| piece(w, i)).collect::<Vec<_>>())
        .filter(|p| within_patterns(&lift(&Lang::from([p.clone()]), up), domain))
        .collect();
    all.into_iter().collect()
}

/// Every non-empty set of the smaller side with the largest set of the other side that goes
/// with all of it, when that is not empty.
fn largest_pairs(
    heads: &[Vec<Letter>],
    tails: &[Vec<Letter>],
    in_x: &impl Fn(&[Letter], &[Letter]) -> bool,
) -> Vec<(Lang<Letter>, Lang<Letter>)> {
    let swap = tails.len() < heads.len();
    let (small, large) = if swap { (tails, heads) } else { (heads, tails) };
    let related = |s: &[Letter], l: &[Letter]| if swap { in_x(l, s) } else { in_x(s, l) };
    let mut pairs = Vec::new();
    for mask in 1u64..(1 << small.len()) {
        let chosen: Lang<Letter> = (0..small.len())
            .filter(|i| mask & (1 << i) != 0)
            .map(|i| small[i].clone())
            .collect();
        let others: Lang<Letter> = large
            .iter()
            .filter(|l| chosen.iter().all(|s| related(s, l)))
            .cloned()
            .collect();
        if others.is_empty() {
            continue;
        }
        pairs.push(if swap {
            (others, chosen)
        } else {
            (chosen, others)
        });
    }
    pairs
}

/// A function value of one word, for building reference functions.
pub fn function_value(function: Function) -> Lang<Letter> {
    Lang::from([vec![Letter::Fun(Box::new(function))]])
}
