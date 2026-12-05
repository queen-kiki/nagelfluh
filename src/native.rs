//! A module made in Rust, which a host serves under its name (`Host::with_native`): its members
//! in order, each a builtin the host computes (a kernel `Primitive`) or a term written in
//! nagelfluh, which may read the core's names and the members before it. Knows the kernel's
//! builtins; nothing of how a host loads a module.

use std::sync::Arc;

use crate::kernel::Primitive;

/// A native module: its name and its members in order.
pub struct NativeModule {
    pub name: String,
    pub members: Vec<(String, Member)>,
}

/// One member of a native module.
pub enum Member {
    /// A function on numbers the host computes.
    Builtin(Arc<dyn Primitive>),
    /// A term in nagelfluh.
    Definition(String),
}
