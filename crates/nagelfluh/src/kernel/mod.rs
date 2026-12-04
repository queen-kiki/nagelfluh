//! The kernel: terms and their evaluation.
//!
//! A term is a symbol with children. The set of symbols is open: `Term::new` builds a term from
//! any `Symbol`, `Term::get` asks whether a term has a given one. Evaluation is strict, by
//! environments (`eval.rs`). Knows no parser, no module and no program built on it.

mod alternatives;
mod elim;
mod eval;
mod hint;
mod named;
mod param;
mod print;
mod sum;
mod term;
mod tuple;

pub use alternatives::{
    AlgebraError, Alternative, Former, MAX_ALTERNATIVES, alternatives, covers, same, within,
};
pub use elim::{Elim, Intro};
pub use eval::{deep, evaluate, evaluate_closed, session};
pub use hint::Hint;
pub use named::{Named, named};
pub use param::Param;
pub use print::MAX_PRINTED;
pub use sum::{Sum, nothing, sum};
pub use term::{Children, Node, Symbol, Term};
pub use tuple::{Tuple, tuple, unit};
