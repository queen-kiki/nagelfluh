//! A module made in Rust, which a host serves under its name (`Host::with_native`): its members
//! in order. A member is a value the host made; a term written in nagelfluh, which may read the
//! core's names and the members before it; a function on data written for one tuple per
//! argument (`function.rs`), which runs as an operation of the core (`lift.rs`); or an
//! operation on whole sets (`whole.rs`). The file of the same name declares each function and
//! operation with `native def`, giving it its type. Knows the core's values; nothing of how a
//! host loads a module.

mod function;
mod lift;
mod whole;

use std::sync::Arc;

use nagelfluh_core::{program::Operation, run::run, value::Value};

pub use function::{Called, FromData, Gives, IntoData, Name, Native, Pointwise};
pub use lift::{Lifted, MAX_COMBINATIONS};
pub use whole::Whole;

use crate::parse::key as keys;

/// A native module: its name and its members in order.
pub struct NativeModule {
    pub name: String,
    pub members: Vec<(String, Member)>,
}

/// One member of a native module.
pub enum Member {
    /// A value the host made.
    Value(Value),
    /// A term in nagelfluh.
    Definition(String),
    /// A function on data, which has a value only where `native def` gives it a type: it is
    /// no field of the module's record.
    Function(Arc<dyn Native>),
    /// An operation on whole sets of `arity` arguments, given the bound of its result first;
    /// like a function, no field of the module's record.
    Operation {
        operation: Arc<dyn Operation>,
        arity: usize,
    },
}

impl NativeModule {
    /// The module `name`, with no members yet.
    pub fn new(name: &str) -> NativeModule {
        NativeModule {
            name: name.to_owned(),
            members: Vec::new(),
        }
    }

    /// The module with the value `value` as its member `name`.
    pub fn value(mut self, name: &str, value: Value) -> NativeModule {
        self.members.push((name.to_owned(), Member::Value(value)));
        self
    }

    /// The module with the term `source` as its member `name`.
    pub fn definition(mut self, name: &str, source: &str) -> NativeModule {
        let member = Member::Definition(source.to_owned());
        self.members.push((name.to_owned(), member));
        self
    }

    /// The module with `function` as its member `name`: a Rust function of one to three
    /// arguments, each read from a tuple (`FromData`), giving data (`IntoData`), or `Option` of
    /// it when it may give nothing.
    pub fn function<Arguments>(
        mut self,
        name: &str,
        function: impl Pointwise<Arguments>,
    ) -> NativeModule {
        let member = Member::Function(function.native());
        self.members.push((name.to_owned(), member));
        self
    }

    /// The module with `operation` as its member `name`, an operation on whole sets of `arity`
    /// arguments: given the bound of its result first, then each argument.
    pub fn operation(
        mut self,
        name: &str,
        arity: usize,
        operation: Arc<dyn Operation>,
    ) -> NativeModule {
        let member = Member::Operation { operation, arity };
        self.members.push((name.to_owned(), member));
        self
    }

    /// The member `name`.
    pub fn member(&self, name: &str) -> Option<&Member> {
        let found = self.members.iter().find(|(member, _)| member == name);
        found.map(|(_, member)| member)
    }

    /// The names of its functions and operations, in order: what its file must declare.
    pub fn functions(&self) -> impl Iterator<Item = &str> {
        let functions = self.members.iter();
        functions
            .filter(|(_, member)| matches!(member, Member::Function(_) | Member::Operation { .. }))
            .map(|(name, _)| name.as_str())
    }
}

/// The key of the native module `module`, `(seal: .., open: ..)` under a seal no scope's key
/// has: the module seals the values it makes and may give `open` as a member.
pub fn key(module: &str) -> Value {
    let pair = keys::pair(&keys::native(module));
    let made = run(&pair, &[]).expect("a pair of functions of constants runs");
    made.value
}
