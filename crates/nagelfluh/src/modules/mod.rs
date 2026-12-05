//! The modules this crate offers: arithmetic and the `.nf` standard library directory.

pub mod arithmetic;
mod arithmetic_table;

/// The directory of the modules this crate ships as files (`math.nf`, `std.nf`), for a host.
pub const DIRECTORY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/modules");
