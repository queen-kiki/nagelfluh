//! A module made in Rust, which a host serves under its name (`Host::with_native`): its members
//! in order, each a value the host made, such as a function over an operation of its own
//! (`nagelfluh_core::program::Operation`), or a term written in nagelfluh, which may read the
//! core's names and the members before it. Knows the core's values; nothing of how a host loads
//! a module.

use nagelfluh_core::value::Value;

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
