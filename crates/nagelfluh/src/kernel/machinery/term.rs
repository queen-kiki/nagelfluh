//! Terms and symbols in general.

use crate::kernel::{fitting::AtomPart, unknown::AsInput};
use std::{
    any::Any,
    collections::BTreeSet,
    fmt::{self, Debug, Display, Formatter},
    ops::Range,
    sync::{Arc, Weak},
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

    /// Whether every node of this symbol is made once per value (`intern.rs`): two built from
    /// equal parts are the same node, and two different nodes are unequal without a walk.
    const INTERNED: bool = false;

    /// Tries to rewrite the node. The children arrive evaluated (values), and come back in `Err`
    /// when the rule does not fire; the node is then a value as it is. A term returned in `Ok`
    /// is evaluated in turn. The default never fires.
    ///
    /// A rule may call `Term::whnf` on a child: on a value it is that value, without a walk.
    fn rule(&self, children: Self::Children) -> Result<Term, Self::Children> {
        Err(children)
    }

    fn display(&self, children: &Self::Children, f: &mut Formatter<'_>) -> fmt::Result;

    /// The place in the source this node was written at, if the symbol keeps it.
    fn span(&self) -> Option<Range<usize>> {
        None
    }

    /// This node as an atom one level up (SPEC section 4). `None`: the atom has no level in it
    /// and lifts to itself. Tuples and sums are lifted through their alternatives, not here.
    fn lift(&self, _children: &Self::Children) -> Option<Term> {
        None
    }

    /// This atom one level down, the atom whose lift it is; `None` when it has none (a name or
    /// literal on level 0, a universe `Univ 0`, a closure). The default: none.
    fn lower(&self, _children: &Self::Children) -> Option<Term> {
        None
    }

    /// The part of this atom, as an argument, whose lift is in the domain atom `domain`, when
    /// neither equality nor `holds` decides it (`fitting.rs`): a box overlapping a box, a function
    /// against a function. The default: they share nothing.
    fn part_within(&self, _children: &Self::Children, _domain: &Term) -> AtomPart {
        AtomPart::Disjoint
    }

    /// Whether this atom, read as a type, holds the atom `other` beyond being equal to it (a
    /// base type holds its literals). The default: nothing beyond equality.
    fn holds(&self, _children: &Self::Children, _other: &Term) -> bool {
        false
    }

    /// Whether this atom, read as a type, covers the run of consecutive atoms `run`, of any
    /// length, beyond covering one atom by equality or `holds` (a universe covers every run on
    /// its level). The default: no run.
    fn covers_run(&self, _children: &Self::Children, _run: &[Term]) -> bool {
        false
    }

    /// Whether this atom is on level `level`: every name in it, at any depth, has that level
    /// (SPEC section 7). An atom with nothing in it is on every level. The default: on none.
    fn on_level(&self, _children: &Self::Children, _level: u32) -> bool {
        false
    }

    /// Adds to `into` the level of every name in this atom, at any depth (`level.rs`). The
    /// default: none, an atom without names or without a level.
    fn levels(&self, _children: &Self::Children, _into: &mut BTreeSet<u32>) {}

    /// What a not-yet-known value of this atom, read as a type, is (`unknown.rs`). The
    /// default: not supported.
    fn as_input(&self, _children: &Self::Children) -> AsInput {
        AsInput::Unsupported
    }

    /// The instance of what an interned node computes with (a primitive, a filter), by its
    /// address: two nodes that print alike but compute with different instances are different
    /// nodes (`intern.rs`). The default: none beyond its `Debug` form.
    fn instance(&self) -> usize {
        0
    }

    /// The symbol's name in messages.
    fn name(&self) -> String {
        let full = std::any::type_name::<Self>();
        full.rsplit("::").next().unwrap_or(full).to_owned()
    }
}

/// The address of the value behind `shared`, its identity as an instance: equal for clones of
/// one `Arc`, different for two values built apart, whatever their names.
pub fn instance_of<T: ?Sized>(shared: &Arc<T>) -> usize {
    Arc::as_ptr(shared).cast::<()>() as usize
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
    fn interned(&self) -> bool;
    fn binders(&self) -> i32;
    fn map_children(self: Arc<Self>, f: &mut dyn FnMut(Term) -> Term) -> Term;
    /// Tries the symbol's rule once. `Err` holds the node when the rule did not fire.
    fn step(self: Arc<Self>) -> Result<Term, Term>;
    fn display(&self, f: &mut Formatter<'_>) -> fmt::Result;
    fn span(&self) -> Option<Range<usize>>;
    fn lift(&self) -> Option<Term>;
    fn lower(&self) -> Option<Term>;
    fn part_within(&self, domain: &Term) -> AtomPart;
    fn holds(&self, other: &Term) -> bool;
    fn covers_run(&self, run: &[Term]) -> bool;
    fn on_level(&self, level: u32) -> bool;
    fn levels(&self, into: &mut BTreeSet<u32>);
    fn as_input(&self) -> AsInput;
}

impl<S: Symbol> AnyNode for Node<S> {
    fn span(&self) -> Option<Range<usize>> {
        self.sym.span()
    }

    fn lift(&self) -> Option<Term> {
        self.sym.lift(&self.children)
    }

    fn holds(&self, other: &Term) -> bool {
        self.sym.holds(&self.children, other)
    }

    fn lower(&self) -> Option<Term> {
        self.sym.lower(&self.children)
    }

    fn part_within(&self, domain: &Term) -> AtomPart {
        self.sym.part_within(&self.children, domain)
    }

    fn covers_run(&self, run: &[Term]) -> bool {
        self.sym.covers_run(&self.children, run)
    }

    fn on_level(&self, level: u32) -> bool {
        self.sym.on_level(&self.children, level)
    }

    fn levels(&self, into: &mut BTreeSet<u32>) {
        self.sym.levels(&self.children, into)
    }

    fn as_input(&self) -> AsInput {
        self.sym.as_input(&self.children)
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    /// Two interned nodes at different addresses are different values.
    fn eq_node(&self, other: &dyn AnyNode) -> bool {
        !S::INTERNED
            && other
                .as_any()
                .downcast_ref::<Self>()
                .is_some_and(|other| self == other)
    }

    fn interned(&self) -> bool {
        S::INTERNED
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
        crate::kernel::print::write(self, |term, f| term.0.display(f), f)
    }
}

impl Debug for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.0)
    }
}

/// A term held without keeping it alive (`intern.rs`).
#[derive(Clone)]
pub(in crate::kernel) struct WeakTerm(Weak<dyn AnyNode>);

impl WeakTerm {
    pub fn upgrade(&self) -> Option<Term> {
        self.0.upgrade().map(Term)
    }

    pub fn alive(&self) -> bool {
        self.0.strong_count() > 0
    }
}

impl Term {
    /// The node of `sym` over `children`; for an interned symbol the one node of that value.
    pub fn new<S: Symbol>(sym: S, children: S::Children) -> Self {
        match S::INTERNED {
            true => crate::kernel::intern::intern(sym, children),
            false => Term::plain(sym, children),
        }
    }

    /// A new node, whether or not its symbol is interned.
    pub(in crate::kernel) fn plain<S: Symbol>(sym: S, children: S::Children) -> Self {
        Term(Arc::new(Node { sym, children }))
    }

    pub(in crate::kernel) fn downgrade(&self) -> WeakTerm {
        WeakTerm(Arc::downgrade(&self.0))
    }

    /// Whether this node is interned: equal to another node only at the same address.
    pub fn interned(&self) -> bool {
        self.0.interned()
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

    /// Where this node was written, if its symbol keeps it.
    pub fn span(&self) -> Option<Range<usize>> {
        self.0.span()
    }

    /// This term as an atom one level up (`Symbol::lift`); an atom without levels is itself.
    pub fn lift_atom(&self) -> Term {
        self.0.lift().unwrap_or_else(|| self.clone())
    }

    /// This atom one level down (`Symbol::lower`).
    pub fn lower_atom(&self) -> Option<Term> {
        self.0.lower()
    }

    /// The part of this argument atom within the domain atom `domain` (`Symbol::part_within`).
    pub fn part_within(&self, domain: &Term) -> AtomPart {
        self.0.part_within(domain)
    }

    /// Whether this atom holds `other` beyond equality (`Symbol::holds`).
    pub fn holds(&self, other: &Term) -> bool {
        self.0.holds(other)
    }

    /// Whether this atom covers the run `run` beyond one atom (`Symbol::covers_run`).
    pub fn covers_run(&self, run: &[Term]) -> bool {
        self.0.covers_run(run)
    }

    /// Whether this atom is on level `level` (`Symbol::on_level`).
    pub fn on_level(&self, level: u32) -> bool {
        self.0.on_level(level)
    }

    /// Adds the levels of the names in this atom to `into` (`Symbol::levels`).
    pub fn levels(&self, into: &mut BTreeSet<u32>) {
        self.0.levels(into)
    }

    /// What a not-yet-known value of this atom, read as a type, is (`Symbol::as_input`).
    pub fn as_input(&self) -> AsInput {
        self.0.as_input()
    }

    /// Tries the symbol's rule once on this node as it is. `Err` holds the node when the rule
    /// did not fire.
    pub(in crate::kernel) fn step(self) -> Result<Term, Term> {
        self.0.step()
    }

    /// The value of this closed term, strictly evaluated. Inside a rule, on a child that is
    /// already a value, it is that value, found without a walk.
    pub fn whnf(self) -> Self {
        crate::kernel::eval::evaluate_closed(&self)
    }
}
