//! The kernel: terms and their evaluation.
//!
//! A term is a symbol with children. The set of symbols is open: `Term::new` builds a term from
//! any `Symbol`, `Term::get` asks whether a term has a given one. Evaluation is strict, by
//! environments (`eval.rs`). Knows no parser, no module and no program built on it.

mod alternatives;
mod elim;
mod eval;
mod hint;
mod lift;
mod literal;
mod named;
mod number;
mod of_type;
mod param;
mod print;
mod sum;
mod term;
mod text;
mod tuple;

pub use alternatives::{
    AlgebraError, Alternative, Former, MAX_ALTERNATIVES, alternatives, covers, same, within,
};
pub use elim::{Elim, Intro};
pub use eval::{deep, evaluate, evaluate_closed, session};
pub use hint::Hint;
pub use lift::lift;
pub use literal::{BaseType, Literal, LiteralKind, base_type, literal};
pub use named::{Named, named};
pub use number::{Number, NumberValue, num_type, number};
pub use of_type::of_type;
pub use param::Param;
pub use print::MAX_PRINTED;
pub use sum::{Sum, nothing, sum};
pub use term::{Children, Node, Symbol, Term};
pub use text::{Text, TextValue, text, text_type};
pub use tuple::{Tuple, tuple, unit};
