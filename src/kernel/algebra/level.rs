//! The levels a term sits on: the level of every name in it, at any depth (SPEC section 7),
//! each atom stating its own through `Symbol::levels`. A label `l: e` takes its level from
//! here. Knows no kind of atom.

use std::collections::BTreeSet;

use crate::kernel::{alternatives::alternatives, term::Term};

/// The levels of the names of every atom of every alternative of `term`, lowest first. Empty
/// when it has no names: `()`, `!`, `{}`, a function.
pub fn levels(term: &Term) -> BTreeSet<u32> {
    let mut found = BTreeSet::new();
    for atom in alternatives(term).iter().flatten() {
        atom.levels(&mut found);
    }
    found
}
