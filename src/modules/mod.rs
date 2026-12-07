//! The modules this crate offers: arithmetic, counting, universes, arrays, and the `.nf`
//! standard library directory.

pub mod arithmetic;
mod arithmetic_table;
pub mod counting;
pub mod data;
pub mod universe;

/// The directory of the modules this crate ships as files (`data.nf`, `std.nf`), for a host.
pub const DIRECTORY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/modules");
