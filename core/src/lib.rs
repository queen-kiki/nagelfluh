//! The nagelfluh core: data, values, programs, running and checking, as the Lean core in
//! `model/Core` states them. Data is `data`; a value is data, a record that holds a function,
//! or a function (`value`); a program is run on values or checked on types (`run`), and what
//! it drops on the way are its findings.

pub mod data;
mod deep;
pub mod findings;
pub mod program;
pub mod run;
pub mod value;

pub use deep::deep;
