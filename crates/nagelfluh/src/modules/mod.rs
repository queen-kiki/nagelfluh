//! The modules this crate offers, written against the glue crate as a host's would be.

pub mod arithmetic;
mod arithmetic_table;
pub mod filters;
pub mod scene;

use nagelfluh_module::Module;

/// The modules every program has: the scene's givens, arithmetic and vectors, and the filters.
/// The track types are `viz-data`'s module, which a host loads.
pub fn standard() -> Vec<Module> {
    vec![scene::module(), arithmetic::module(), filters::module()]
}
