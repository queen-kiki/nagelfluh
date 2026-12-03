//! Terms and symbols in general.

use std::{
    any::Any,
    fmt::{self, Debug, Display, Formatter},
    sync::Arc,
};

/// The children of a node: some container of terms.
pub trait Children: PartialEq + Clone + Debug + Send + Sync + 'static {
    /// Applies `f` to each term, in order.
    fn map(self, f: &mut dyn FnMut(Term) -> Term) -> Self;
}

impl Children for () {
    fn map(self, _: &mut dyn FnMut(Term) -> Term) -> Self {}
}

impl Children for Term {
    fn map(self, f: &mut dyn FnMut(Term) -> Term) -> Self {
        f(self)
    }
}

impl<const N: usize> Children for [Term; N] {
    fn map(self, f: &mut dyn FnMut(Term) -> Term) -> Self {
        <[Term; N]>::map(self, f)
    }
}

impl Children for Vec<Term> {
    fn map(self, f: &mut dyn FnMut(Term) -> Term) -> Self {
        self.into_iter().map(f).collect()
    }
}

/// One term followed by more children.
impl<A: Children> Children for (Term, A) {
    fn map(self, f: &mut dyn FnMut(Term) -> Term) -> Self {
        (f(self.0), self.1.map(f))
    }
}

/// The part of a node that is not its children.
pub trait Symbol: PartialEq + Clone + Debug + Send + Sync + 'static {
    type Children: Children;

    /// How many binders this symbol puts around its children.
    const BINDERS: i32 = 0;

    /// Tries to rewrite the node. The children arrive unreduced, and come back in `Err` when
    /// the rule does not fire. The default never fires.
    ///
    /// A rule may call `Term::whnf` on a child and look at its symbol, but no further down:
    /// `Term::reduce` relies on a stuck node staying stuck when its children are reduced.
    fn rule(&self, children: Self::Children) -> Result<Term, Self::Children> {
        Err(children)
    }

    fn display(&self, children: &Self::Children, f: &mut Formatter<'_>) -> fmt::Result;
}

/// A symbol together with its children.
#[derive(PartialEq, Clone, Debug)]
pub struct Node<S: Symbol> {
    pub sym: S,
    pub children: S::Children,
}

/// `Node<S>` for any `S`, its only implementor.
trait AnyNode: Any + Debug + Send + Sync {
    fn as_any(&self) -> &dyn Any;
    fn eq_node(&self, other: &dyn AnyNode) -> bool;
    fn binders(&self) -> i32;
    fn map_children(self: Arc<Self>, f: &mut dyn FnMut(Term) -> Term) -> Term;
    /// Tries the symbol's rule once. `Err` holds the node when the rule did not fire.
    fn step(self: Arc<Self>) -> Result<Term, Term>;
    fn display(&self, f: &mut Formatter<'_>) -> fmt::Result;
}

impl<S: Symbol> AnyNode for Node<S> {
    fn as_any(&self) -> &dyn Any {
        self
    }

    fn eq_node(&self, other: &dyn AnyNode) -> bool {
        other
            .as_any()
            .downcast_ref::<Self>()
            .is_some_and(|other| self == other)
    }

    fn binders(&self) -> i32 {
        S::BINDERS
    }

    fn map_children(self: Arc<Self>, f: &mut dyn FnMut(Term) -> Term) -> Term {
        let Node { sym, children } = Arc::unwrap_or_clone(self);
        Term::new(sym, children.map(f))
    }

    fn step(self: Arc<Self>) -> Result<Term, Term> {
        let Node { sym, children } = Arc::unwrap_or_clone(self);
        match sym.rule(children) {
            Ok(term) => Ok(term),
            Err(children) => Err(Term::new(sym, children)),
        }
    }

    fn display(&self, f: &mut Formatter<'_>) -> fmt::Result {
        self.sym.display(&self.children, f)
    }
}

#[derive(Clone)]
pub struct Term(Arc<dyn AnyNode>);

impl PartialEq for Term {
    fn eq(&self, other: &Self) -> bool {
        // Shared subterms are equal without a walk.
        std::ptr::addr_eq(Arc::as_ptr(&self.0), Arc::as_ptr(&other.0)) || self.0.eq_node(&*other.0)
    }
}

impl Display for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        self.0.display(f)
    }
}

impl Debug for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.0)
    }
}

impl Term {
    pub fn new<S: Symbol>(sym: S, children: S::Children) -> Self {
        Term(Arc::new(Node { sym, children }))
    }

    /// The symbol and children of this term, if its symbol is an `S`.
    pub fn get<S: Symbol>(&self) -> Option<(&S, &S::Children)> {
        let node = self.0.as_any().downcast_ref::<Node<S>>()?;
        Some((&node.sym, &node.children))
    }

    /// Identifies this node in memory: two terms with the same address are the same node.
    /// Valid while the term is alive.
    pub fn address(&self) -> usize {
        Arc::as_ptr(&self.0) as *const () as usize
    }

    /// How many binders this term puts around its children.
    pub fn binders(&self) -> i32 {
        self.0.binders()
    }

    /// Rebuilds the term with `f` applied to each direct child.
    pub fn map_children(self, f: &mut dyn FnMut(Term) -> Term) -> Self {
        self.0.map_children(f)
    }

    /// Weak head normal form: rewrites at the root until no rule fires.
    pub fn whnf(self) -> Self {
        let mut term = self;
        loop {
            match term.0.step() {
                Ok(next) => term = next,
                Err(stuck) => return stuck,
            }
        }
    }

    /// Normal form, in normal order: the root first, then the children.
    pub fn reduce(self) -> Self {
        self.whnf().map_children(&mut Term::reduce)
    }
}
