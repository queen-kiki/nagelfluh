//! Base types a module declares (`Sound`): an atom on a level that holds no literal. Its values
//! are opaque to the language; a program meets them as unknowns of the type, which lift to it.
//! Knows no module and no particular type.

use std::{
    collections::BTreeSet,
    fmt::{self, Formatter},
    sync::Arc,
};

use crate::kernel::{
    term::{Symbol, Term},
    unknown::AsInput,
};

/// The level an opaque type is written without `@n` at: the type of values on level 0.
const PLAIN_LEVEL: u32 = 1;

/// The base type `name` declared by the module `module`, on a level.
#[derive(PartialEq, Clone, Debug)]
pub struct OpaqueType {
    pub module: Arc<str>,
    pub name: Arc<str>,
    pub level: u32,
}

/// The base type `name` of the module `module`, holding values on level `level - 1`.
pub fn opaque_type(module: &str, name: &str, level: u32) -> Term {
    Term::new(
        OpaqueType {
            module: module.into(),
            name: name.into(),
            level,
        },
        (),
    )
}

impl OpaqueType {
    fn at(&self, level: u32) -> Term {
        opaque_type(&self.module, &self.name, level)
    }
}

impl Symbol for OpaqueType {
    type Children = ();

    /// The name, with `@n` when the level is not `PLAIN_LEVEL`.
    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(&self.name)?;
        if self.level != PLAIN_LEVEL {
            write!(f, "@{}", self.level)?;
        }
        Ok(())
    }

    fn lift(&self, _: &()) -> Option<Term> {
        Some(self.at(self.level + 1))
    }

    fn lower(&self, _: &()) -> Option<Term> {
        Some(self.at(self.level.checked_sub(1)?))
    }

    fn on_level(&self, _: &(), level: u32) -> bool {
        self.level == level
    }

    fn levels(&self, _: &(), into: &mut BTreeSet<u32>) {
        into.insert(self.level);
    }

    /// One of its values, not known yet.
    fn as_input(&self, _: &()) -> AsInput {
        AsInput::Base
    }
}
