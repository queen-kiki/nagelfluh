//! Labels (SPEC sections 6 and 8): `l: e` is written for the box `{l, e}`, with `l` a named atom
//! at a level, and `t.l` reads the contents of the boxes that start with `l`, at any level.
//! Knows boxes, named atoms and universes: a universe in an alternative, or at the start of a
//! box, may stand for a box with the label, which is an error.

use super::{
    alternatives::{AlgebraError, Former, alternatives, from_alternatives, push_new},
    boxed::{Boxed, boxed},
    named::{Named, named},
    term::Term,
    tuple::tuple,
    universe::Universe,
};

/// `name@level: e`, the box `{name@level, e}`.
pub fn field(name: &str, level: u32, e: &Term) -> Result<Term, AlgebraError> {
    boxed(&tuple(&[named(name, level), e.clone()])?)
}

/// `term.name`: from each alternative, for every box whose content starts with `name` on any
/// level, the rest of that content; summed. A missing label gives `!`.
pub fn get(term: &Term, name: &str) -> Result<Term, AlgebraError> {
    let mut words = Vec::new();
    for (part, word) in alternatives(term).iter().enumerate() {
        if word.iter().any(may_hide_label) {
            return Err(AlgebraError::MeetsUniverse {
                at: Former::Get { part },
            });
        }
        for content in word.iter().filter_map(|atom| labelled(atom, name)) {
            push_new(&mut words, content.to_vec(), Former::Get { part })?;
        }
    }
    Ok(from_alternatives(words))
}

/// The content after the label, when `atom` is a box that starts with `name`.
fn labelled<'a>(atom: &'a Term, name: &str) -> Option<&'a [Term]> {
    let (Boxed, inside) = atom.get::<Boxed>()?;
    let (label, rest) = inside.split_first()?;
    let (Named { name: found, .. }, ()) = label.get::<Named>()?;
    (**found == *name).then_some(rest)
}

/// A universe, or a box that starts with one: either may stand for a box with any label.
fn may_hide_label(atom: &Term) -> bool {
    let is_universe = |atom: &Term| atom.get::<Universe>().is_some();
    is_universe(atom)
        || atom
            .get::<Boxed>()
            .and_then(|(Boxed, inside)| inside.first())
            .is_some_and(is_universe)
}
