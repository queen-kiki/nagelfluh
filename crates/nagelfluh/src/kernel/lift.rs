//! `lift`: one level up in every position (SPEC section 4). Goes through the alternatives of a
//! term and lets each atom lift itself (`Symbol::lift`). Knows no kind of atom.

use super::{
    alternatives::{AlgebraError, Former, alternatives, from_alternatives, push_new},
    term::Term,
};

/// `lift term`: every atom of every alternative one level up.
pub fn lift(term: &Term) -> Result<Term, AlgebraError> {
    let mut words = Vec::new();
    for (part, word) in alternatives(term).iter().enumerate() {
        let lifted = word.iter().map(Term::lift_atom).collect();
        push_new(&mut words, lifted, Former::Lift { part })?;
    }
    Ok(from_alternatives(words))
}
