//! Projection `t.i` (SPEC section 8): from each alternative its atom at position `i`, counted
//! from 0, as a one-atom alternative; summed. An alternative too short gives nothing. Knows one
//! kind of atom, the universe: a universe at or before the position makes the position unknown,
//! which is an error, or under checking a larger value.

use super::{
    alternatives::{AlgebraError, Former, alternatives, from_alternatives, push_new},
    findings::Looked,
    sum::nothing,
    term::Term,
    universe::Universe,
};

/// `term.position`.
pub fn project(term: &Term, position: usize) -> Result<Term, AlgebraError> {
    Ok(project_reported(term, position, false)?.value)
}

/// `term.position`, with how many alternatives were too short. With `at_least`, an alternative
/// with a universe at or before the position gives, instead of an error, the universe and every
/// atom after it: the atom at the position is then one of the universe's run, within the
/// universe, or one the run pushed there, which comes after it.
pub(super) fn project_reported(
    term: &Term,
    position: usize,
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
        let at = || Former::Project { part };
        let first_universe = word
            .iter()
            .take(position + 1)
            .position(|atom| atom.get::<Universe>().is_some());
        match (first_universe, word.get(position)) {
            (Some(_), _) if !at_least => return Err(AlgebraError::MeetsUniverse { at: at() }),
            (Some(start), _) => {
                looked.limited = true;
                for atom in &word[start..] {
                    push_new(&mut found, vec![atom.clone()], at())?;
                }
            }
            (None, Some(atom)) => push_new(&mut found, vec![atom.clone()], at())?,
            (None, None) => looked.missing += 1,
        }
    }
    looked.value = from_alternatives(found);
    Ok(looked)
}
