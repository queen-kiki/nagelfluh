//! The sum `a | b` and its zero `!` (SPEC [2.4] to [2.6]). A sum node holds two or more
//! alternatives, each an atom or a tuple, none covered by another; it keeps the order in which
//! they were first written, and nothing reads that order as meaning. Knows no kind of atom.

use std::fmt::{self, Formatter};

use crate::kernel::{
    alternatives::{AlgebraError, Former, alternatives, from_alternatives, push_new},
    term::{Symbol, Term},
};

/// The symbol of a sum of two or more alternatives, or of `!` with none.
#[derive(PartialEq, Clone, Debug)]
pub struct Sum;

impl Symbol for Sum {
    type Children = Vec<Term>;

    /// `,` binds tighter than `|`, so an alternative that is a tuple needs no parentheses.
    fn display(&self, alternatives: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        if alternatives.is_empty() {
            return f.write_str("!");
        }
        for (position, alternative) in alternatives.iter().enumerate() {
            if position > 0 {
                f.write_str(" | ")?;
            }
            write!(f, "{alternative}")?;
        }
        Ok(())
    }
}

/// `!`: no alternative, the zero of `|` and of `,`.
pub fn nothing() -> Term {
    Term::new(Sum, Vec::new())
}

/// `parts[0] | parts[1] | ..` in normal form: the alternatives of every part, first written
/// first, without repeats. No parts is `!`.
pub fn sum(parts: &[Term]) -> Result<Term, AlgebraError> {
    let mut words = Vec::new();
    for (part, term) in parts.iter().enumerate() {
        for word in alternatives(term) {
            push_new(&mut words, word, Former::Sum { part })?;
        }
    }
    Ok(from_alternatives(words))
}
