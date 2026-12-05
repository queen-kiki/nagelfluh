//! One node per value for the symbols that ask for it (`Symbol::INTERNED`): a computed unknown
//! built twice from the same parts is the same node, so equality of such nodes is a comparison
//! of addresses and a deep, shared DAG costs nothing to compare.
//!
//! The table lives for the process, behind a lock, so terms built on different threads or in
//! different evaluations still meet. It holds its nodes weakly: a node lives as long as a term
//! holds it, and a dead entry is replaced when its key comes again and swept when the table has
//! doubled since the last sweep. A key names the symbol (its type, its `Debug` form and the
//! instance it computes with, `Symbol::instance`) and, for
//! each child, its atoms: an interned atom by its address, any other atom (a number, an unknown,
//! a base type) as itself. An address in a live entry stays valid, since the node holds its
//! children; one in a dead entry is never trusted, since the entry is replaced.
//!
//! Knows terms and the alternatives view; no particular symbol.

use std::{
    any::TypeId,
    collections::HashMap,
    hash::{DefaultHasher, Hash, Hasher},
    sync::{LazyLock, Mutex},
};

use crate::kernel::{
    alternatives::alternatives,
    term::{Children, Symbol, Term, WeakTerm},
};

/// The table is swept of dead entries when it holds this many, or twice as many as after the
/// last sweep.
const FIRST_SWEEP: usize = 4096;

/// One atom of a key. A leaf carries its hash, computed before the table is locked: printing
/// it may build interned nodes.
#[derive(Clone, Debug)]
enum AtomKey {
    Address(usize),
    Leaf(Term, u64),
}

impl PartialEq for AtomKey {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (AtomKey::Address(a), AtomKey::Address(b)) => a == b,
            (AtomKey::Leaf(a, _), AtomKey::Leaf(b, _)) => a == b,
            _ => false,
        }
    }
}

impl Eq for AtomKey {}

impl Hash for AtomKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            AtomKey::Address(address) => address.hash(state),
            AtomKey::Leaf(_, hash) => hash.hash(state),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Key {
    symbol: TypeId,
    head: String,
    instance: usize,
    children: Vec<Vec<Vec<AtomKey>>>,
}

#[derive(Default)]
struct Table {
    nodes: HashMap<Key, WeakTerm>,
    next_sweep: usize,
}

static TABLE: LazyLock<Mutex<Table>> = LazyLock::new(|| {
    Mutex::new(Table {
        nodes: HashMap::new(),
        next_sweep: FIRST_SWEEP,
    })
});

/// The node of `sym` over `children`: the one already built from the same parts while it is
/// alive, else a new one.
pub(in crate::kernel) fn intern<S: Symbol>(sym: S, children: S::Children) -> Term {
    let key = key_of(&sym, &children);
    let mut table = TABLE
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    if let Some(found) = table.nodes.get(&key).and_then(WeakTerm::upgrade) {
        return found;
    }
    let made = Term::plain(sym, children);
    table.nodes.insert(key, made.downgrade());
    if table.nodes.len() >= table.next_sweep {
        table.nodes.retain(|_, node| node.alive());
        table.next_sweep = (2 * table.nodes.len()).max(FIRST_SWEEP);
    }
    made
}

fn key_of<S: Symbol>(sym: &S, children: &S::Children) -> Key {
    let mut terms = Vec::new();
    children.clone().map(&mut |child| {
        terms.push(child.clone());
        child
    });
    Key {
        symbol: TypeId::of::<S>(),
        head: format!("{sym:?}"),
        instance: sym.instance(),
        children: terms.iter().map(child_key).collect(),
    }
}

fn child_key(child: &Term) -> Vec<Vec<AtomKey>> {
    alternatives(child)
        .into_iter()
        .map(|word| word.into_iter().map(atom_key).collect())
        .collect()
}

fn atom_key(atom: Term) -> AtomKey {
    match atom.interned() {
        true => AtomKey::Address(atom.address()),
        false => {
            // A leaf has no hash of its own; its printed form is short and equal for equal
            // leaves.
            let mut hasher = DefaultHasher::new();
            atom.to_string().hash(&mut hasher);
            AtomKey::Leaf(atom, hasher.finish())
        }
    }
}
