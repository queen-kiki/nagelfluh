//! A named atom at a level, `x@n` (SPEC section 1): a base name and a natural number. An atom is
//! one letter of a tuple. Knows nothing of tuples, sums or levels beyond holding one.

use std::{
    fmt::{self, Formatter},
    sync::Arc,
};

use super::term::{Symbol, Term};

/// The symbol of `x@n`. Two are equal when name and level are.
#[derive(PartialEq, Eq, Clone, Debug)]
pub struct Named {
    pub name: Arc<str>,
    pub level: u32,
}

impl Symbol for Named {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}@{}", self.name, self.level)
    }
}

/// The term `name@level`.
pub fn named(name: &str, level: u32) -> Term {
    Term::new(
        Named {
            name: name.into(),
            level,
        },
        (),
    )
}
