//! Projection `t.i` (SPEC section 8): from each alternative its atom at position `i`, counted
//! from 0, as a one-atom alternative; summed. An alternative too short gives nothing. Knows no
//! kind of atom.

use super::{
    alternatives::{AlgebraError, Former, alternatives, from_alternatives, push_new},
    term::Term,
};

/// `term.position`.
pub fn project(term: &Term, position: usize) -> Result<Term, AlgebraError> {
    let mut words = Vec::new();
    for (part, word) in alternatives(term).iter().enumerate() {
        if let Some(atom) = word.get(position) {
            push_new(&mut words, vec![atom.clone()], Former::Project { part })?;
        }
    }
    Ok(from_alternatives(words))
}
