//! The modules this crate offers, written against the glue crate as a host's would be.

pub mod arithmetic;
mod arithmetic_table;
pub mod track;

use nagelfluh_module::Module;

/// The modules every program has: arithmetic and vectors, and the track types.
pub fn standard() -> Vec<Module> {
    vec![arithmetic::module(), track::module()]
}
