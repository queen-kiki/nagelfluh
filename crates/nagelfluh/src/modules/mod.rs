//! The modules this crate offers: arithmetic, the scene's inputs, and a track (its features and
//! the filters of a signal). Each is written against the glue crate as a host's would be.

pub mod arithmetic;
mod arithmetic_table;
pub mod scene;
pub mod track;

/// The directory of the modules this crate ships as files (`sdf.nf`), for a host to serve.
pub const DIRECTORY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/modules");
