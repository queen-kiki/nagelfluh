//! The tuple `a, b` and its unit `()` (SPEC [2.1] to [2.3], [2.7], [2.8]). A tuple node holds
//! atoms only, never one and never a sum: `tuple` distributes over the sums of its parts and
//! flattens, through the alternatives view. Knows no particular kind of atom.

use std::fmt::{self, Formatter};

use crate::kernel::{
    alternatives::{AlgebraError, Former, alternatives, from_alternatives, push_new},
    term::{Symbol, Term},
};

/// The symbol of a flat tuple of two or more atoms, or of `()` with none.
#[derive(PartialEq, Clone, Debug)]
pub struct Tuple;

impl Symbol for Tuple {
    type Children = Vec<Term>;

    fn display(&self, atoms: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        if atoms.is_empty() {
            return f.write_str("()");
        }
        for (position, atom) in atoms.iter().enumerate() {
            if position > 0 {
                f.write_str(", ")?;
            }
            write!(f, "{atom}")?;
        }
        Ok(())
    }
}

/// `()`: the empty tuple, the unit of `,`.
pub fn unit() -> Term {
    Term::new(Tuple, Vec::new())
}

/// `parts[0], parts[1], ..` in normal form: every concatenation of one alternative of each part,
/// in order, without repeats. No parts is `()`.
pub fn tuple(parts: &[Term]) -> Result<Term, AlgebraError> {
    let mut words: Vec<Vec<Term>> = vec![Vec::new()];
    for (part, term) in parts.iter().enumerate() {
        let right = alternatives(term);
        let mut joined = Vec::new();
        for left in &words {
            for tail in &right {
                let word = left.iter().chain(tail).cloned().collect();
                push_new(&mut joined, word, Former::Tuple { part })?;
            }
        }
        words = joined;
    }
    Ok(from_alternatives(words))
}
