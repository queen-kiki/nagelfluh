//! The reduced nagelfluh kernel: sets of flat tuples of atoms, lifting, closures,
//! side-by-side application, structural `fold`, and pure scalar/vector host primitives.

mod algebra;
mod functions;
mod machinery;

use algebra::{
    alternatives, atom, boxed, label, level, lift, literal, named, number, of_type, project,
    repeated, sum, text, tuple,
};
use functions::{
    apply, builtin, check, closure, evaluation, findings, fitting, fold, function_type, program,
    side_by_side, within,
};
use machinery::{eval, print, term};

pub use alternatives::{
    AlgebraError, Alternative, Former, MAX_ALTERNATIVES, alternatives, covers, same, within,
};
pub use apply::{Fit, apply, fits};
pub use atom::{Atom, atom_any, atom_at};
pub use boxed::{Boxed, Unbox, boxed, unbox, unbox_fn};
pub use builtin::{Builtin, Primitive, PrimitiveError, builtin};
pub use check::{Checked, Ran, check, check_seen, run, run_seen};
pub use closure::{Closure, closure};
pub use eval::deep;
pub use evaluation::{EvalError, MAX_APPLICATIONS, MAX_UNROLLED_APPLICATIONS, evaluate};
pub use findings::{Finding, FindingKind, Misfit, Seen, Severity};
pub use fitting::{AtomPart, Part, part};
pub use fold::{Fold, MAX_UNROLL, Nat, NatTree, fold, fold_fn, nat_fn, nat_tree};
pub use function_type::{arrow, cod, dom};
pub use label::{field, get, get_at};
pub use level::levels;
pub use lift::{lift, lower_normal_form};
pub use literal::{BaseType, Literal, LiteralKind, base_type, literal};
pub use named::{Named, named};
pub use number::{IntType, Number, NumberValue, int_type, is_whole, num_type, number};
pub use of_type::of_type;
pub use print::MAX_PRINTED;
pub use program::{Names, Place, Program, Scope, Written};
pub use project::project;
pub use repeated::{Many, Repeated, anything, many_fn, repeated, univ};
pub use side_by_side::MAX_SIDE_BY_SIDE;
pub use sum::{Sum, nothing, sum};
pub use term::{Children, Node, Symbol, Term};
pub use text::{Text, TextValue, text, text_type};
pub use tuple::{Tuple, tuple, unit};
pub use within::{Within, within_fn};
