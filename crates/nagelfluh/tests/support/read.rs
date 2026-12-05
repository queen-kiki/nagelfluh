//! Kernel terms read as sets of the model's words. A base type reads as every value of its kind
//! in `numbers` or `texts` on its level; the caller includes a value its terms never write.

use nagelfluh::kernel::{BaseType, Boxed, Literal, Named, Number, Term, Text, alternatives};

use super::{Lang, Letter, letters, one, sum, tup};

/// The values a base type stands for.
pub struct Values<'a> {
    pub numbers: &'a [f64],
    pub texts: &'a [&'a str],
}

pub fn read(term: &Term, values: &Values) -> Lang<Letter> {
    let mut all = Lang::new();
    for word in alternatives(term) {
        all = sum(&all, &read_word(&word, values));
    }
    all
}

fn read_word(word: &[Term], values: &Values) -> Lang<Letter> {
    let mut words = one();
    for atom in word {
        words = tup(&words, &letters(&read_atom(atom, values)));
    }
    words
}

/// The letters one kernel atom stands for.
fn read_atom(term: &Term, values: &Values) -> Vec<Letter> {
    if let Some((n, ())) = term.get::<Named>() {
        return vec![Letter::Name(n.name.to_string(), n.level)];
    }
    if let Some((l, ())) = term.get::<Literal<Number>>() {
        return vec![Letter::Number(l.value.0.to_bits(), l.level)];
    }
    if let Some((l, ())) = term.get::<Literal<Text>>() {
        return vec![Letter::Text(l.value.0.to_string(), l.level)];
    }
    if let Some((b, ())) = term.get::<BaseType<Number>>() {
        let level = b.level;
        return values
            .numbers
            .iter()
            .map(|v| Letter::Number(v.to_bits(), level))
            .collect();
    }
    if let Some((b, ())) = term.get::<BaseType<Text>>() {
        let level = b.level;
        return values
            .texts
            .iter()
            .map(|t| Letter::Text((*t).into(), level))
            .collect();
    }
    if let Some((Boxed, inside)) = term.get::<Boxed>() {
        return read_word(inside, values)
            .into_iter()
            .map(Letter::Box)
            .collect();
    }
    if let Some(level) = term.universe_level() {
        let index = level
            .checked_sub(1)
            .expect("a universe of the values on a level");
        return vec![Letter::Univ(index)];
    }
    panic!("unknown atom {term}")
}
