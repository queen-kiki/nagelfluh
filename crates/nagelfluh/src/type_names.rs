//! The names modules give to types, for showing a checked type by its name: a type a used
//! module provides under a label, at any depth of its record, is shown as that label alone
//! (`std.math.Vec3` as `Vec3`). The first name found wins. Knows the kernel and the host, not
//! the editor's graph.

use crate::{
    host::Host,
    kernel::{Boxed, Named, OpaqueType, Term, alternatives, levels, tuple},
};

/// Types by name, in the order the modules provide them.
#[derive(Clone, Debug, Default)]
pub struct TypeNames {
    named: Vec<(Term, String)>,
}

impl TypeNames {
    /// The names the modules `used` give to types.
    pub fn of(host: &Host, used: impl IntoIterator<Item = impl AsRef<str>>) -> TypeNames {
        let mut names = TypeNames::default();
        for module in used {
            if let Ok(value) = host.module(module.as_ref()) {
                names.collect(&value);
            }
        }
        names
    }

    /// The name of `type_of`, when a module names exactly it.
    pub fn name(&self, type_of: &Term) -> Option<&str> {
        let named = self.named.iter().find(|(term, _)| term == type_of);
        named.map(|(_, name)| name.as_str())
    }

    /// Adds the types the record `value` provides under labels, through records inside it.
    fn collect(&mut self, value: &Term) {
        let words = alternatives(value);
        let [word] = words.as_slice() else {
            return;
        };
        for atom in word {
            let Some((Boxed, content)) = atom.get::<Boxed>() else {
                continue;
            };
            let Some((label, held)) = content.split_first() else {
                continue;
            };
            let Some((label, ())) = label.get::<Named>() else {
                continue;
            };
            let Ok(held) = tuple(held) else {
                continue;
            };
            let record = held.get::<Boxed>().is_some()
                || alternatives(&held)
                    .iter()
                    .flatten()
                    .any(|a| a.get::<Boxed>().is_some());
            if record {
                self.collect(&held);
            } else if names_a_type(&held) && self.name(&held).is_none() {
                self.named.push((held, label.name.to_string()));
            }
        }
    }
}

/// Whether `term` is a type worth a name: every atom above level 0, and more than a base type
/// of a module on its own, which prints as its name already.
fn names_a_type(term: &Term) -> bool {
    let found = levels(term);
    let above = !found.is_empty() && found.iter().all(|&level| level >= 1);
    above && term.get::<OpaqueType>().is_none()
}
