//! The kernel: terms and their reduction.
//!
//! A term is a symbol with children. The set of symbols is open: `Term::new` builds a term from
//! any `Symbol`, `Term::get` asks whether a term has a given one. Evaluation is strict, by
//! environments (`eval.rs`): a value is a term whose children are values, or a closure.

mod atom;
mod boolean;
mod check;
mod elim;
mod eval;
mod function;
mod hint;
mod nat;
mod param;
mod poly;
mod print;
mod record;
mod term;
mod tuple;
mod universe;

pub use atom::{Float, Int, Lit, TextType};
pub use boolean::{BoolType, If, Truth, if_term};
pub use check::{Checker, TypeError};
pub use elim::{Elim, Intro};
pub use eval::{
    Level, apply, deep, evaluate, evaluate_closed, normalize, read_back, read_back_at, session,
    unroll_step,
};
pub use function::{Ann, Apply, Closure, Lam, LamOf, Pi};
pub use hint::Hint;
pub use nat::{NatType, nat_type};
pub use param::Param;
pub use poly::{AppliedTyping, Poly};
pub use print::MAX_PRINTED;
pub use record::{Boxed, LabelProject, Labelled, Unbox, box_contents, field, unbox_term};
pub use term::{Children, Node, Symbol, Term};
pub use tuple::{NumType, Project, Tup, literal_width, num_type, width_of};
pub use universe::{KindSort, TypeSort, check_type, pi_sort, type_sort};
