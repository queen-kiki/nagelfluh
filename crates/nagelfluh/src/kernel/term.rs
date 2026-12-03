//! Terms and symbols in general.

use std::{
    any::Any,
    fmt::{self, Debug, Display, Formatter},
    ops::Range,
    sync::Arc,
};

use super::check::{Checker, TypeError};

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

    /// Tries to rewrite the node. The children arrive evaluated (values), and come back in `Err`
    /// when the rule does not fire; the node is then a value as it is. A term returned in `Ok`
    /// is evaluated in turn. The default never fires.
    ///
    /// A rule may call `Term::whnf` on a child: on a value it is that value, without a walk.
    fn rule(&self, children: Self::Children) -> Result<Term, Self::Children> {
        Err(children)
    }

    fn display(&self, children: &Self::Children, f: &mut Formatter<'_>) -> fmt::Result;

    /// The type of a node of this symbol, from its children (unevaluated terms) and the
    /// checker's context. The default: a node of this symbol cannot have its type inferred.
    fn infer(&self, _children: &Self::Children, cx: &mut Checker) -> Result<Term, TypeError> {
        Err(cx.cannot_infer(&self.name()))
    }

    /// Checks a node against `expected`, a type value. The default infers and compares.
    fn check(
        &self,
        children: &Self::Children,
        expected: &Term,
        cx: &mut Checker,
    ) -> Result<(), TypeError> {
        let found = self.infer(children, cx)?;
        cx.convert(&found, expected)
    }

    /// The type of this node applied to `arguments`, for symbols whose type depends on their
    /// arguments' types (a builtin at every width, `iterate` at every state type). `None`: the
    /// node is typed alone and its applications by its function type.
    fn infer_applied(
        &self,
        _children: &Self::Children,
        _arguments: &[Term],
        _cx: &mut Checker,
    ) -> Option<Result<Term, TypeError>> {
        None
    }

    /// The place in the source this node was written at, if the symbol keeps it.
    fn span(&self) -> Option<Range<usize>> {
        None
    }

    /// The symbol's name in messages.
    fn name(&self) -> String {
        let full = std::any::type_name::<Self>();
        full.rsplit("::").next().unwrap_or(full).to_owned()
    }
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
    fn infer(&self, cx: &mut Checker) -> Result<Term, TypeError>;
    fn check(&self, expected: &Term, cx: &mut Checker) -> Result<(), TypeError>;
    fn infer_applied(
        &self,
        arguments: &[Term],
        cx: &mut Checker,
    ) -> Option<Result<Term, TypeError>>;
    fn span(&self) -> Option<Range<usize>>;
}

impl<S: Symbol> AnyNode for Node<S> {
    fn infer(&self, cx: &mut Checker) -> Result<Term, TypeError> {
        self.sym.infer(&self.children, cx)
    }

    fn check(&self, expected: &Term, cx: &mut Checker) -> Result<(), TypeError> {
        self.sym.check(&self.children, expected, cx)
    }

    fn infer_applied(
        &self,
        arguments: &[Term],
        cx: &mut Checker,
    ) -> Option<Result<Term, TypeError>> {
        self.sym.infer_applied(&self.children, arguments, cx)
    }

    fn span(&self) -> Option<Range<usize>> {
        self.sym.span()
    }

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
    /// With sharing: a subterm reached twice is printed once, named (`print.rs`).
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        super::print::write(self, |term, f| term.0.display(f), f)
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

    /// The type of this term (`Symbol::infer`); used by the checker, which keeps the span.
    pub(super) fn infer_node(&self, cx: &mut Checker) -> Result<Term, TypeError> {
        self.0.infer(cx)
    }

    pub(super) fn check_node(&self, expected: &Term, cx: &mut Checker) -> Result<(), TypeError> {
        self.0.check(expected, cx)
    }

    pub(super) fn infer_applied(
        &self,
        arguments: &[Term],
        cx: &mut Checker,
    ) -> Option<Result<Term, TypeError>> {
        self.0.infer_applied(arguments, cx)
    }

    /// Where this node was written, if its symbol keeps it.
    pub fn span(&self) -> Option<Range<usize>> {
        self.0.span()
    }

    /// Tries the symbol's rule once on this node as it is. `Err` holds the node when the rule
    /// did not fire.
    pub(super) fn step(self) -> Result<Term, Term> {
        self.0.step()
    }

    /// The value of this closed term, strictly evaluated. Inside a rule, on a child that is
    /// already a value, it is that value, found without a walk.
    pub fn whnf(self) -> Self {
        super::eval::session(|| super::eval::evaluate(&self, &[]))
    }

    /// Normal form: the value read back as a term. For checked terms, which terminate.
    pub fn reduce(self) -> Self {
        super::eval::normalize(&self)
    }
}
