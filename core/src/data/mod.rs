//! Data: sets of flat tuples of atoms, the `Data` of the evaluator in the Lean core
//! (`model/Core/Evaluator.lean`). An atom is a leaf or a box; a box has an optional label and
//! holds a tuple. Types are data one level up, written with the same formers, `T*` and
//! recursion through a box. Knows nothing of functions.

mod atoms;
mod decide;
mod formers;
mod hedge;
mod include;
mod label;
mod leaf;
mod leaf_set;
mod meet;
mod print;
mod recursive;
mod tuples;

pub use atoms::Atoms;
pub use hedge::{Data, MAX_ALTERNATIVES, Variable};
pub use label::{Label, LabelName, Seal};
pub use leaf::{Leaf, Level, Token};
pub use leaf_set::{Described, LeafSet};
pub use print::Names;
pub use tuples::{Atom, Tuple};

/// What stops a piece of data from being built.
#[derive(Clone, PartialEq, Eq, Debug, thiserror::Error)]
pub enum DataError {
    #[error("more than {limit} alternatives")]
    TooManyAlternatives { limit: usize },
    #[error("a recursive type names itself outside a box")]
    Unguarded,
    #[error("`*` of tuples that are not single atoms")]
    ManyOfTuples,
    #[error("more than {limit} states to decide `within`")]
    TooManyStates { limit: usize },
    /// An operation of a host that does not keep what its host declares of it, found where the
    /// host checks it.
    #[error("{operation} {broken}")]
    Broken { operation: String, broken: String },
}
