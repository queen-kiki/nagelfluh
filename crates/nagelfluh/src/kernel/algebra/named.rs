//! A named atom at a level, `x@n` (SPEC section 1): a base name and a natural number. An atom is
//! one letter of a tuple. Knows nothing of tuples or sums.

use std::{
    collections::BTreeSet,
    fmt::{self, Formatter},
    sync::Arc,
};

use crate::kernel::{
    term::{Symbol, Term},
    unknown::AsInput,
};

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

    /// `lift x@n = x@(n+1)` [4.5].
    fn lift(&self, _: &()) -> Option<Term> {
        Some(named(&self.name, self.level + 1))
    }

    fn lower(&self, _: &()) -> Option<Term> {
        Some(named(&self.name, self.level.checked_sub(1)?))
    }

    fn on_level(&self, _: &(), level: u32) -> bool {
        self.level == level
    }

    fn levels(&self, _: &(), into: &mut BTreeSet<u32>) {
        into.insert(self.level);
    }

    /// A name one level up has one value, the name below it.
    fn as_input(&self, _: &()) -> AsInput {
        AsInput::OneValue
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
