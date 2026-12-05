//! Literals and their base types. A literal is an atom with a value and a level; the base type
//! of a kind is one atom that holds every literal of that kind on its own level, and is what a
//! literal one level down has as type (SPEC section 5, base types; `big` in the Lean model).
//! A kind of literal is one `LiteralKind` in its own file. Knows no particular kind.

use std::{
    collections::BTreeSet,
    fmt::{self, Debug, Display, Formatter},
};

use crate::kernel::{
    term::{Symbol, Term},
    unknown::AsInput,
};

/// The level a base type is written without `@n` at: the type of literals on level 0.
const BASE_TYPE_PLAIN_LEVEL: u32 = 1;

/// A kind of literal: its values and the name of its base type.
pub trait LiteralKind: PartialEq + Clone + Debug + Send + Sync + 'static {
    /// A value as written; equality of values is equality of literals.
    type Value: PartialEq + Clone + Debug + Display + Send + Sync + 'static;
    /// The base type's name as printed, `Num`.
    const TYPE_NAME: &'static str;
    /// Additional atoms held by this base type on `level` (e.g. `Num` holds `Int`).
    fn holds_subtype(_level: u32, _other: &Term) -> bool {
        false
    }
}

/// A literal of kind `K`: a value at a level.
#[derive(PartialEq, Clone, Debug)]
pub struct Literal<K: LiteralKind> {
    pub value: K::Value,
    pub level: u32,
}

/// The base type of kind `K` at a level: holds the literals of `K` on that level.
#[derive(PartialEq, Clone, Debug)]
pub struct BaseType<K: LiteralKind> {
    pub level: u32,
    kind: std::marker::PhantomData<K>,
}

/// The literal `value` on level `level`.
pub fn literal<K: LiteralKind>(value: K::Value, level: u32) -> Term {
    Term::new(Literal::<K> { value, level }, ())
}

/// The base type of `K` holding the literals on level `level`.
pub fn base_type<K: LiteralKind>(level: u32) -> Term {
    Term::new(
        BaseType::<K> {
            level,
            kind: std::marker::PhantomData,
        },
        (),
    )
}

impl<K: LiteralKind> Symbol for Literal<K> {
    type Children = ();

    /// As written, with `@n` when the level is not 0.
    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.value)?;
        if self.level != 0 {
            write!(f, "@{}", self.level)?;
        }
        Ok(())
    }

    fn lift(&self, _: &()) -> Option<Term> {
        Some(literal::<K>(self.value.clone(), self.level + 1))
    }

    fn lower(&self, _: &()) -> Option<Term> {
        Some(literal::<K>(self.value.clone(), self.level.checked_sub(1)?))
    }

    fn on_level(&self, _: &(), level: u32) -> bool {
        self.level == level
    }

    fn levels(&self, _: &(), into: &mut BTreeSet<u32>) {
        into.insert(self.level);
    }

    /// A literal one level up has one value, the literal below it.
    fn as_input(&self, _: &()) -> AsInput {
        AsInput::OneValue
    }
}

impl<K: LiteralKind> Symbol for BaseType<K> {
    type Children = ();

    /// The name, with `@n` when the level is not `BASE_TYPE_PLAIN_LEVEL`.
    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(K::TYPE_NAME)?;
        if self.level != BASE_TYPE_PLAIN_LEVEL {
            write!(f, "@{}", self.level)?;
        }
        Ok(())
    }

    fn lift(&self, _: &()) -> Option<Term> {
        Some(base_type::<K>(self.level + 1))
    }

    fn lower(&self, _: &()) -> Option<Term> {
        Some(base_type::<K>(self.level.checked_sub(1)?))
    }

    /// On the level of the literals it holds: a sum of them.
    fn on_level(&self, _: &(), level: u32) -> bool {
        self.level == level
    }

    fn levels(&self, _: &(), into: &mut BTreeSet<u32>) {
        into.insert(self.level);
    }

    /// One of its literals, not known yet.
    fn as_input(&self, _: &()) -> AsInput {
        AsInput::Base
    }

    fn holds(&self, _: &(), other: &Term) -> bool {
        other
            .get::<Literal<K>>()
            .is_some_and(|(literal, ())| literal.level == self.level)
            || K::holds_subtype(self.level, other)
    }
}
