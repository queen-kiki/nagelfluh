//! The pairing of a symbol with its elimination.

use std::{
    fmt::{self, Formatter},
    marker::PhantomData,
};

use super::{
    check::{Checker, TypeError},
    term::{Children, Symbol, Term},
};

/// A symbol whose nodes can be eliminated by `Elim<Self>`.
pub trait Intro: Symbol {
    /// What the elimination takes besides the head.
    type Args: Children;

    /// Eliminates a node of this symbol, given its children. The arguments follow the contract
    /// of `Symbol::rule`.
    fn beta(&self, children: &Self::Children, args: Self::Args) -> Result<Term, Self::Args>;

    fn display_elim(head: &Term, args: &Self::Args, f: &mut Formatter<'_>) -> fmt::Result;

    /// The type of the elimination of `head` by `args`: the elimination rule's typing.
    fn infer_elim(head: &Term, args: &Self::Args, cx: &mut Checker) -> Result<Term, TypeError>;
}

/// The elimination of `I`: a head and arguments. Tries `I::beta` when the head reduces to an `I`.
#[derive(PartialEq, Clone, Debug)]
pub struct Elim<I>(PhantomData<I>);

impl<I> Default for Elim<I> {
    fn default() -> Self {
        Elim(PhantomData)
    }
}

impl<I: Intro> Symbol for Elim<I> {
    type Children = (Term, I::Args);

    fn rule(&self, (head, args): (Term, I::Args)) -> Result<Term, (Term, I::Args)> {
        let head = head.whnf();
        let Some((intro, children)) = head.get::<I>() else {
            return Err((head, args));
        };
        match intro.beta(children, args) {
            Ok(term) => Ok(term),
            Err(args) => Err((head, args)),
        }
    }

    fn display(&self, (head, args): &(Term, I::Args), f: &mut Formatter<'_>) -> fmt::Result {
        I::display_elim(head, args, f)
    }

    fn infer(&self, (head, args): &(Term, I::Args), cx: &mut Checker) -> Result<Term, TypeError> {
        I::infer_elim(head, args, cx)
    }
}
