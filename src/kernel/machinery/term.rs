//! Terms and symbols in general.

use crate::kernel::fitting::AtomPart;
use std::{
    any::Any,
    collections::BTreeSet,
    fmt::{self, Debug, Display, Formatter},
    sync::Arc,
};

/// The children of a node: some container of terms.
pub trait Children: PartialEq + Clone + Debug + Send + Sync + 'static {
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

impl<A: Children> Children for (Term, A) {
    fn map(self, f: &mut dyn FnMut(Term) -> Term) -> Self {
        (f(self.0), self.1.map(f))
    }
}

/// The part of a node that is not its children.
pub trait Symbol: PartialEq + Clone + Debug + Send + Sync + 'static {
    type Children: Children;

    fn display(&self, children: &Self::Children, f: &mut Formatter<'_>) -> fmt::Result;

    /// This node as an atom one level up. `None`: lifts to itself.
    fn lift(&self, _children: &Self::Children) -> Option<Term> {
        None
    }

    /// This atom one level down; `None` when it has none. An atom that lifts to itself lowers to
    /// itself.
    fn lower(&self, children: &Self::Children) -> Option<Term> {
        match self.lift(children) {
            None => Some(Term::new(self.clone(), children.clone())),
            Some(_) => None,
        }
    }

    /// The part of this atom within `domain` when neither equality nor `holds` decides it.
    fn part_within(&self, _children: &Self::Children, _domain: &Term) -> AtomPart {
        AtomPart::Disjoint
    }

    /// Whether this atom, read as a type, holds `other` beyond equality.
    fn holds(&self, _children: &Self::Children, _other: &Term) -> bool {
        false
    }

    /// Whether this atom covers the run `run` beyond one atom.
    fn covers_run(&self, _children: &Self::Children, _run: &[Term]) -> bool {
        false
    }

    /// When this atom covers a run atom by atom, each within some `T` (a run type `T*`): `T`.
    fn run_content(&self, _children: &Self::Children) -> Option<Term> {
        None
    }

    /// When this atom is a universe, every run of atoms on one level (`Atom@n*`): that level.
    fn universe_level(&self, _children: &Self::Children) -> Option<u32> {
        None
    }

    /// Whether the values of this atom are all on a level or none are, so `on_level` decides
    /// it: an atom that covers no runs.
    fn level_pure(&self, children: &Self::Children) -> bool {
        !self.covers_run(children, &[])
    }

    /// Whether this atom is on level `level`.
    fn on_level(&self, _children: &Self::Children, _level: u32) -> bool {
        false
    }

    /// Adds to `into` the level of every name in this atom, at any depth.
    fn levels(&self, _children: &Self::Children, _into: &mut BTreeSet<u32>) {}
}

/// A symbol together with its children.
#[derive(PartialEq, Clone, Debug)]
pub struct Node<S: Symbol> {
    pub sym: S,
    pub children: S::Children,
}

trait AnyNode: Any + Debug + Send + Sync {
    fn as_any(&self) -> &dyn Any;
    fn eq_node(&self, other: &dyn AnyNode) -> bool;
    fn map_children(self: Arc<Self>, f: &mut dyn FnMut(Term) -> Term) -> Term;
    fn display(&self, f: &mut Formatter<'_>) -> fmt::Result;
    fn lift(&self) -> Option<Term>;
    fn lower(&self) -> Option<Term>;
    fn part_within(&self, domain: &Term) -> AtomPart;
    fn holds(&self, other: &Term) -> bool;
    fn covers_run(&self, run: &[Term]) -> bool;
    fn run_content(&self) -> Option<Term>;
    fn universe_level(&self) -> Option<u32>;
    fn level_pure(&self) -> bool;
    fn on_level(&self, level: u32) -> bool;
    fn levels(&self, into: &mut BTreeSet<u32>);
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

    fn map_children(self: Arc<Self>, f: &mut dyn FnMut(Term) -> Term) -> Term {
        let Node { sym, children } = Arc::unwrap_or_clone(self);
        Term::new(sym, children.map(f))
    }

    fn display(&self, f: &mut Formatter<'_>) -> fmt::Result {
        self.sym.display(&self.children, f)
    }

    fn lift(&self) -> Option<Term> {
        self.sym.lift(&self.children)
    }

    fn lower(&self) -> Option<Term> {
        self.sym.lower(&self.children)
    }

    fn part_within(&self, domain: &Term) -> AtomPart {
        self.sym.part_within(&self.children, domain)
    }

    fn holds(&self, other: &Term) -> bool {
        self.sym.holds(&self.children, other)
    }

    fn covers_run(&self, run: &[Term]) -> bool {
        self.sym.covers_run(&self.children, run)
    }

    fn run_content(&self) -> Option<Term> {
        self.sym.run_content(&self.children)
    }

    fn universe_level(&self) -> Option<u32> {
        self.sym.universe_level(&self.children)
    }

    fn level_pure(&self) -> bool {
        self.sym.level_pure(&self.children)
    }

    fn on_level(&self, level: u32) -> bool {
        self.sym.on_level(&self.children, level)
    }

    fn levels(&self, into: &mut BTreeSet<u32>) {
        self.sym.levels(&self.children, into)
    }
}

#[derive(Clone)]
pub struct Term(Arc<dyn AnyNode>);

impl PartialEq for Term {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::addr_eq(Arc::as_ptr(&self.0), Arc::as_ptr(&other.0)) || self.0.eq_node(&*other.0)
    }
}

impl Display for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        crate::kernel::print::write(self, |term, f| term.0.display(f), f)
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

    pub fn get<S: Symbol>(&self) -> Option<(&S, &S::Children)> {
        let node = self.0.as_any().downcast_ref::<Node<S>>()?;
        Some((&node.sym, &node.children))
    }

    pub fn address(&self) -> usize {
        Arc::as_ptr(&self.0) as *const () as usize
    }

    pub fn map_children(self, f: &mut dyn FnMut(Term) -> Term) -> Self {
        self.0.map_children(f)
    }

    pub fn lift_atom(&self) -> Term {
        self.0.lift().unwrap_or_else(|| self.clone())
    }

    pub fn lower_atom(&self) -> Option<Term> {
        self.0.lower()
    }

    pub fn part_within(&self, domain: &Term) -> AtomPart {
        self.0.part_within(domain)
    }

    pub fn holds(&self, other: &Term) -> bool {
        self.0.holds(other)
    }

    pub fn covers_run(&self, run: &[Term]) -> bool {
        self.0.covers_run(run)
    }

    /// Whether this atom stands for runs of any length (a universe, a run type): it covers the
    /// empty run.
    pub fn covers_runs(&self) -> bool {
        self.covers_run(&[])
    }

    pub fn run_content(&self) -> Option<Term> {
        self.0.run_content()
    }

    pub fn universe_level(&self) -> Option<u32> {
        self.0.universe_level()
    }

    pub fn level_pure(&self) -> bool {
        self.0.level_pure()
    }

    pub fn on_level(&self, level: u32) -> bool {
        self.0.on_level(level)
    }

    pub fn levels(&self, into: &mut BTreeSet<u32>) {
        self.0.levels(into)
    }
}
