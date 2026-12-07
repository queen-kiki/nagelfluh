//! A module made in Rust, which a host serves under its name (`Host::with_native`): its members
//! in order, each a value the host made, such as a function over an operation of its own
//! (`nagelfluh_core::program::Operation`), or a term written in nagelfluh, which may read the
//! core's names and the members before it. Knows the core's values; nothing of how a host loads
//! a module.

use nagelfluh_core::{run::run, value::Value};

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
}

/// The key of the native module `module`, `(seal: .., open: ..)` under a seal no scope's key
/// has: the module seals the values it makes and may give `open` as a member.
pub fn key(module: &str) -> Value {
    let pair = keys::pair(&keys::native(module));
    let made = run(&pair, &[]).expect("a pair of functions of constants runs");
    made.value
}
