//! The kernel: terms and their reduction.
//!
//! A term is a symbol with children. The set of symbols is open: `Term::new` builds a term from
//! any `Symbol`, `Term::get` asks whether a term has a given one. Reduction is normal order.

mod atom;
mod elim;
mod function;
mod hint;
mod param;
mod term;
mod tuple;

pub use atom::{Float, Int, Lit};
pub use elim::{Elim, Intro};
pub use function::{Apply, Lam};
pub use hint::Hint;
pub use param::Param;
pub use term::{Children, Node, Symbol, Term};
pub use tuple::{Project, Tup};
