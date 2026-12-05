//! The names modules give to types, for showing a checked type by its name: a type a used
//! module, or one it uses in turn, provides under a label is shown as that label alone (`std.math.Vec3` as `Vec3`,
//! `render.Camera` as `Camera`). A record that holds values is a module inside the module and
//! is looked into; a record that is wholly a type is one type, its labels no names. A base
//! type on its own (`Num`) takes no name. The first name found wins. Knows the kernel and the host, not
//! the editor's graph.

use crate::{
    host::Host,
    kernel::{BaseType, Boxed, Named, Number, OpaqueType, Term, Text, alternatives, levels, tuple},
};

/// Types by name, in the order the modules provide them.
#[derive(Clone, Debug, Default)]
pub struct TypeNames {
    named: Vec<(Term, String)>,
}

impl TypeNames {
    /// The names the modules `used`, and those they use in turn, give to types.
    pub fn of(host: &Host, used: impl IntoIterator<Item = impl AsRef<str>>) -> TypeNames {
        let used: Vec<String> = used.into_iter().map(|u| u.as_ref().to_owned()).collect();
        let mut names = TypeNames::default();
        for (_, value) in host.reached(&used) {
            names.collect(&value);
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
            let atoms: Vec<Term> = alternatives(&held).into_iter().flatten().collect();
            let record = atoms.iter().any(|a| a.get::<Boxed>().is_some());
            if names_a_type(&held) {
                if self.name(&held).is_none() {
                    self.named.push((held, label.name.to_string()));
                }
            } else if record {
                self.collect(&held);
            }
        }
    }
}

/// Whether `term` is a type worth a name: every atom above level 0, and more than one base
/// type on its own (`Num`, a module's `Sound`), which prints as its name already.
fn names_a_type(term: &Term) -> bool {
    let found = levels(term);
    let above = !found.is_empty() && found.iter().all(|&level| level >= 1);
    let base = term.get::<OpaqueType>().is_some()
        || term.get::<BaseType<Number>>().is_some()
        || term.get::<BaseType<Text>>().is_some();
    above && !base
}
