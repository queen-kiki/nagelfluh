//! Values as text that reads back where it can: a box starting with a name on the level its
//! content is on prints as `l: e`, a name on level 0 as `#name`, a name or literal on a higher
//! level as `x@n` (not readable), an unknown as `?n`, a function as `(x :: D) => ..` with its
//! body elided, `x => ..` when it takes anything. Knows the kernel's kinds of atom; another
//! prints as the kernel writes it.

use std::collections::BTreeSet;

use crate::kernel::{
    Anything, BaseType, Boxed, Closure, Literal, Named, Number, Term, Text, Universe, Unknown,
    alternatives,
};

/// Where an atom is written: alone (the whole term), as an element of a tuple or sum, or as
/// the content of a label, where `l: e` and a function need parentheses.
#[derive(Clone, Copy, PartialEq)]
enum Position {
    Alone,
    Element,
    Tight,
}

/// `term` as source text.
pub fn print(term: &Term) -> String {
    let words = alternatives(term);
    match words.as_slice() {
        [] => "!".to_owned(),
        [word] if word.len() == 1 => atom(&word[0], Position::Alone),
        _ => words
            .iter()
            .map(|w| alternative(w))
            .collect::<Vec<_>>()
            .join(" | "),
    }
}

fn alternative(atoms: &[Term]) -> String {
    if atoms.is_empty() {
        return "()".to_owned();
    }
    atoms
        .iter()
        .map(|a| atom(a, Position::Element))
        .collect::<Vec<_>>()
        .join(", ")
}

fn atom(term: &Term, position: Position) -> String {
    if let Some((named, ())) = term.get::<Named>() {
        return match named.level {
            0 => format!("#{}", named.name),
            level => format!("{}@{level}", named.name),
        };
    }
    if let Some((Boxed, inside)) = term.get::<Boxed>() {
        return box_text(inside, position);
    }
    if let Some((closure, ())) = term.get::<Closure>() {
        return function(closure, position);
    }
    if let Some((unknown, ())) = term.get::<Unknown>() {
        return format!("?{}", unknown.identity);
    }
    let known = term.get::<Literal<Number>>().is_some()
        || term.get::<Literal<Text>>().is_some()
        || term.get::<BaseType<Number>>().is_some()
        || term.get::<BaseType<Text>>().is_some()
        || term.get::<Universe>().is_some()
        || term.get::<Anything>().is_some();
    match known {
        true => term.to_string(),
        false => format!("({term})"),
    }
}

/// `l: e` when the label reads back as it is, else `{..}`.
fn box_text(inside: &[Term], position: Position) -> String {
    let Some((label, content)) = inside.split_first() else {
        return "{}".to_owned();
    };
    match label.get::<Named>() {
        Some((named, ())) if reads_back(named.level, content) => {
            let text = format!("{}: {}", named.name, label_content(content));
            match position {
                Position::Tight => format!("({text})"),
                _ => text,
            }
        }
        _ => format!("{{{}}}", alternative(inside)),
    }
}

/// Whether `l: content` gives the label level `level` back: the level the content is on, or 0
/// when it has no names.
fn reads_back(level: u32, content: &[Term]) -> bool {
    let mut levels = BTreeSet::new();
    for atom in content {
        atom.levels(&mut levels);
    }
    levels.len() <= 1 && levels.first().copied().unwrap_or(0) == level
}

fn label_content(content: &[Term]) -> String {
    match content {
        [] => "()".to_owned(),
        [single] => atom(single, Position::Tight),
        several => format!("({})", alternative(several)),
    }
}

fn function(closure: &Closure, position: Position) -> String {
    let text = match closure.domain.get::<Anything>() {
        Some(_) => "x => ..".to_owned(),
        None => format!("(x :: {}) => ..", print(&closure.domain)),
    };
    match position {
        Position::Alone => text,
        _ => format!("({text})"),
    }
}
