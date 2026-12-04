//! The modules this crate offers: arithmetic, the scene's inputs, the features of a track and
//! the filters of a signal. Arithmetic and the scene are written against the glue crate as a
//! host's would be; features and filters are kernel primitives and filters, which the glue crate
//! cannot describe yet.

pub mod arithmetic;
mod arithmetic_table;
pub mod features;
pub mod filters;
pub mod scene;
