//! The modules this crate offers: the type of counting chains, and the `.nf` standard library
//! directory.

pub mod counting;

/// The directory of the modules this crate ships as files (`std.nf`, `prelude.nf`), for a host.
pub const DIRECTORY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/modules");
