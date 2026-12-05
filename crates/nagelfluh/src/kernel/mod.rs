//! The kernel: terms and their evaluation.
//!
//! A term is a symbol with children. The set of symbols is open: `Term::new` builds a term from
//! any `Symbol`, `Term::get` asks whether a term has a given one. Evaluation is strict, by
//! environments (`machinery/eval.rs`). Knows no parser, no module and no program built on it.

mod algebra;
mod functions;
mod machinery;
mod staging;

use algebra::{
    alternatives, anything, boxed, label, level, lift, literal, named, number, of_type, project,
    repeated, sum, text, tuple, universe,
};
use functions::{
    apply, check, closure, evaluation, findings, fitting, function_type, program, side_by_side,
};
use machinery::{elim, eval, hint, intern, param, print, term};
use staging::{builtin, computed, hole, iterate, knob, looped, opaque, opened, unknown};

pub use alternatives::{
    AlgebraError, Alternative, Former, MAX_ALTERNATIVES, alternatives, covers, same, within,
};
pub use anything::{Anything, anything};
pub use apply::{Fit, apply, fits};
pub use boxed::{Boxed, boxed};
pub use builtin::{Builtin, Filter, FunctionShape, Primitive, PrimitiveError, builtin};
pub use check::{Checked, Ran, check, run};
pub use closure::{Closure, closure};
pub use computed::Computed;
pub use elim::{Elim, Intro};
pub use eval::{deep, evaluate as evaluate_term, evaluate_closed, session};
pub use evaluation::{EvalError, MAX_APPLICATIONS, MAX_UNROLLED_APPLICATIONS, evaluate};
pub use findings::{Finding, FindingKind, Severity};
pub use fitting::{AtomPart, Part, part};
pub use function_type::{arrow, cod, dom};
pub use hint::Hint;
pub use hole::{Hole, hole};
pub use iterate::{Iterate, MAX_UNROLL, iterate};
pub use knob::{Knob, knob};
pub use label::{field, get, get_at};
pub use level::levels;
pub use lift::lift;
pub use literal::{BaseType, Literal, LiteralKind, base_type, literal};
pub use looped::{LoopOutput, LoopParts, numbers_of};
pub use named::{Named, named};
pub use number::{IntType, Number, NumberValue, int_type, is_whole, num_type, number};
pub use of_type::of_type;
pub use opaque::{OpaqueType, opaque_type};
pub use opened::Opened;
pub use param::Param;
pub use print::MAX_PRINTED;
pub use program::{Place, Program};
pub use project::project;
pub use repeated::{Repeated, repeated};
pub use side_by_side::MAX_SIDE_BY_SIDE;
pub use sum::{Sum, nothing, sum};
pub use term::{Children, Node, Symbol, Term};
pub use text::{Text, TextValue, text, text_type};
pub use tuple::{Tuple, tuple, unit};
pub use universe::{Universe, univ};
pub use unknown::{AsInput, Identities, Unknown, UnknownError, substitute, unknowns, unknowns_in};
