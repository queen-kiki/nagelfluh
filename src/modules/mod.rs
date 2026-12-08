//! The modules this crate offers: the type of counting chains, `tiny_std`'s native side, and
//! the `.nf` standard library directory.

pub mod counting;
pub mod tiny_std;

/// The directory of the modules this crate ships as files (`std.nf`, `prelude.nf`), for a host.
pub const DIRECTORY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/modules");
