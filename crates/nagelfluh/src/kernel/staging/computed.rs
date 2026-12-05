//! A computed unknown: a value not known yet because a builtin met unknowns, holding the
//! primitive, its arguments (each a flat tuple of atoms) and, when the result is a vector, which
//! component it is. It stands for one value of `Num` on its level, or of the primitive's result
//! type when that is not numbers, as an `Unknown` does, and lifts to that type atom. Two made the same way from the same parts and the same instance of the primitive (not one of its name) are the same node
//! (`intern.rs`), so a term keeps its sharing and equality is a comparison of addresses. `rebuild` computes it again on new arguments (`substitute`). These are
//! the nodes a shader program is lowered from. Knows builtins; no particular primitive.

use std::{
    collections::BTreeSet,
    fmt::{self, Formatter},
    sync::Arc,
};

use crate::kernel::{
    alternatives::alternatives,
    builtin::{Primitive, PrimitiveError, atom_is_int, combine, run_of, type_on},
    fitting::AtomPart,
    number::{int_type, num_type},
    term::{Symbol, Term, instance_of},
    unknown::part_of_one_value,
};

/// The symbol of a computed unknown; its children are the primitive's arguments.
#[derive(Clone, Debug)]
pub struct Computed {
    pub primitive: Arc<dyn Primitive>,
    /// Which atom of a result wider than one this is.
    pub component: Option<usize>,
    pub level: u32,
    /// Whether this node's type is `Int` rather than `Num` (computed once at construction so
    /// `lift` stays O(1) on deep chains).
    pub is_int: bool,
}

impl PartialEq for Computed {
    fn eq(&self, other: &Self) -> bool {
        instance_of(&self.primitive) == instance_of(&other.primitive)
            && self.component == other.component
            && self.level == other.level
            && self.is_int == other.is_int
    }
}

impl Computed {
    pub(in crate::kernel) fn term(
        primitive: Arc<dyn Primitive>,
        arguments: Vec<Term>,
        component: Option<usize>,
        level: u32,
    ) -> Term {
        let is_int = primitive.result_type().is_none()
            && (primitive.returns_int()
                || (primitive.preserves_int()
                    && arguments
                        .iter()
                        .flat_map(alternatives)
                        .flatten()
                        .all(|a| atom_is_int(&a))));
        Term::new(
            Computed {
                primitive,
                component,
                level,
                is_int,
            },
            arguments,
        )
    }

    /// This unknown made again on `arguments`: a number when they are all known.
    pub fn rebuild(&self, arguments: &[Term]) -> Result<Term, PrimitiveError> {
        let runs: Vec<_> = arguments.iter().map(run_of).collect();
        let widths: Vec<usize> = runs.iter().map(Vec::len).collect();
        let width = self
            .primitive
            .result_width(&widths)
            .ok_or_else(|| PrimitiveError {
                name: self.primitive.name().to_owned(),
                message: format!("takes no widths {widths:?}"),
            })?;
        let mut atoms = combine(&self.primitive, &runs, width, self.level)?;
        Ok(atoms.swap_remove(self.component.unwrap_or(0)))
    }

    /// `Int`, `Num`, or the primitive's result type, one level up.
    fn type_atom(&self) -> Term {
        match self.primitive.result_type() {
            Some(type_atom) => type_on(&type_atom, self.level + 1),
            None if self.is_int => int_type(self.level + 1),
            None => num_type(self.level + 1),
        }
    }
}

impl Symbol for Computed {
    type Children = Vec<Term>;

    /// One node per value, so a deep DAG of them compares by address.
    const INTERNED: bool = true;

    /// The primitive itself, not its name: two modules may each have a constant of one name.
    fn instance(&self) -> usize {
        instance_of(&self.primitive)
    }

    /// `name(a, b)`, `.k` after it for a component.
    fn display(&self, arguments: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}(", self.primitive.name())?;
        for (position, argument) in arguments.iter().enumerate() {
            if position > 0 {
                f.write_str("; ")?;
            }
            write!(f, "{argument}")?;
        }
        f.write_str(")")?;
        match self.component {
            Some(k) => write!(f, ".{k}"),
            None => Ok(()),
        }
    }

    /// Its type atom, one level up.
    fn lift(&self, _: &Vec<Term>) -> Option<Term> {
        Some(self.type_atom())
    }

    fn on_level(&self, _: &Vec<Term>, level: u32) -> bool {
        level == self.level
    }

    fn levels(&self, _: &Vec<Term>, into: &mut BTreeSet<u32>) {
        into.insert(self.level);
    }

    fn part_within(&self, arguments: &Vec<Term>, domain: &Term) -> AtomPart {
        let this = Term::new(self.clone(), arguments.clone());
        part_of_one_value(&this, &self.type_atom(), domain)
    }
}
