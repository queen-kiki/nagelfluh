//! Labels (SPEC sections 6 and 8): `l: e` is written for the box `{l, e}`, with `l` a named atom
//! at a level, and `t.l` reads the contents of the boxes that start with `l`, at any level;
//! `t.l@n` those whose label is on level n only. Knows boxes and named atoms; an atom covering
//! runs (a universe) in an alternative, or at the start of a box, may stand for a box with the
//! label, which is an error, or under checking a larger value.

use crate::kernel::{
    alternatives::{AlgebraError, Alternative, Former, alternatives, from_alternatives, push_new},
    boxed::{Boxed, boxed},
    findings::Looked,
    named::{Named, named},
    sum::nothing,
    term::Term,
    tuple::tuple,
};

/// `name@level: e`, the box `{name@level, e}`.
pub fn field(name: &str, level: u32, e: &Term) -> Result<Term, AlgebraError> {
    boxed(&tuple(&[named(name, level), e.clone()])?)
}

/// `term.name`: from each alternative, for every box whose content starts with `name` on any
/// level, the rest of that content; summed. A missing label gives `!`.
pub fn get(term: &Term, name: &str) -> Result<Term, AlgebraError> {
    Ok(get_reported(term, name, None, false)?.value)
}

/// `term.name@level`: as `get`, for the boxes whose label is `name` on level `level` only.
pub fn get_at(term: &Term, name: &str, level: u32) -> Result<Term, AlgebraError> {
    Ok(get_reported(term, name, Some(level), false)?.value)
}

/// `term.name`, or `term.name@level` with a level, with how many alternatives had no box with
/// the label. With `at_least`, an atom that may hide the label gives, instead of an error, a
/// larger value (`hidden_content`).
pub(in crate::kernel) fn get_reported(
    term: &Term,
    name: &str,
    level: Option<u32>,
    at_least: bool,
) -> Result<Looked, AlgebraError> {
    let words = alternatives(term);
    let mut looked = Looked {
        value: nothing(),
        missing: 0,
        alternatives: words.len(),
        limited: false,
    };
    let mut found = Vec::new();
    for (part, word) in words.iter().enumerate() {
        let at = || Former::Get { part };
        let hiding: Vec<Alternative> = word.iter().filter_map(hidden_content).collect();
        if !hiding.is_empty() && !at_least {
            return Err(AlgebraError::MeetsUniverse { at: at() });
        }
        looked.limited |= !hiding.is_empty();
        let contents: Vec<Alternative> = word
            .iter()
            .filter_map(|atom| labelled(atom, name, level))
            .map(<[Term]>::to_vec)
            .chain(hiding)
            .collect();
        if contents.is_empty() {
            looked.missing += 1;
        }
        for content in contents {
            push_new(&mut found, content, at())?;
        }
    }
    looked.value = from_alternatives(found);
    Ok(looked)
}

/// What an atom that may hide the label stands for at least, as content: a universe `U` holds
/// boxes on its level whose contents are runs on that level, within `U`; a box `{U, rest}`
/// whose label is in `U`'s run has as content the rest of that run and `rest`, within
/// `U, rest`. `None` for an atom that hides nothing.
fn hidden_content(atom: &Term) -> Option<Alternative> {
    if !may_hide_label(atom) {
        return None;
    }
    match atom.get::<Boxed>() {
        Some((Boxed, inside)) => Some(inside.clone()),
        None => Some(vec![atom.clone()]),
    }
}

/// The content after the label, when `atom` is a box that starts with `name`, on `level` when
/// one is given.
fn labelled<'a>(atom: &'a Term, name: &str, level: Option<u32>) -> Option<&'a [Term]> {
    let (Boxed, inside) = atom.get::<Boxed>()?;
    let (label, rest) = inside.split_first()?;
    let (found, ()) = label.get::<Named>()?;
    (*found.name == *name && level.is_none_or(|level| found.level == level)).then_some(rest)
}

/// An atom covering runs (a universe), or a box that starts with one: either may stand for a
/// box with any label.
fn may_hide_label(atom: &Term) -> bool {
    let covers_runs = |atom: &Term| atom.covers_run(&[]);
    covers_runs(atom)
        || atom
            .get::<Boxed>()
            .and_then(|(Boxed, inside)| inside.first())
            .is_some_and(covers_runs)
}
