//! Printing a term with its sharing: a subterm reached more than once is printed once, named
//! `$1`, `$2`, .. after the root (`root where $1 = .., $2 = ..`). A term without sharing prints
//! as each symbol's `display` writes it. Printing is linear in the number of distinct nodes, and
//! cut at `MAX_PRINTED` characters.

use std::{
    cell::Cell,
    collections::HashMap,
    fmt::{self, Formatter},
};

use crate::kernel::term::{Symbol, Term};

/// Printed text is cut after this many characters.
pub const MAX_PRINTED: usize = 1_000_000;

thread_local! {
    /// Set while a term is printed, so the nested `Display` calls of its symbols print plainly.
    static PRINTING: Cell<bool> = const { Cell::new(false) };
}

/// Stands for a shared subterm in the printed text.
#[derive(PartialEq, Clone, Debug)]
pub struct Shared(pub usize);

impl Symbol for Shared {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "${}", self.0)
    }
}

/// Writes `term` with its sharing; called by `Display for Term` at the outermost level.
pub(in crate::kernel) fn write(
    term: &Term,
    plain: impl Fn(&Term, &mut Formatter<'_>) -> fmt::Result,
    f: &mut Formatter<'_>,
) -> fmt::Result {
    if PRINTING.get() {
        return plain(term, f);
    }
    PRINTING.set(true);
    let text = shared_text(term);
    PRINTING.set(false);
    f.write_str(&text)
}

fn shared_text(term: &Term) -> String {
    let mut parents: HashMap<usize, usize> = HashMap::new();
    let mut order: Vec<Term> = Vec::new();
    count(term, &mut parents, &mut order);
    let shared: Vec<&Term> = order
        .iter()
        .filter(|t| parents[&t.address()] > 1 && has_children(t))
        .collect();
    if shared.is_empty() {
        return cut(term.to_string());
    }
    let names: HashMap<usize, usize> = shared
        .iter()
        .enumerate()
        .map(|(i, t)| (t.address(), i + 1))
        .collect();
    let mut named = HashMap::new();
    let mut text = named_copy(term, &names, true, &mut named).to_string();
    for (i, t) in shared.iter().enumerate() {
        let body = named_copy(t, &names, true, &mut named);
        text.push_str(if i == 0 { " where " } else { ", " });
        text.push_str(&format!("${} = {body}", i + 1));
        if text.len() > MAX_PRINTED {
            break;
        }
    }
    cut(text)
}

/// Counts the parents of every node, visiting each once; `order` lists them children first.
fn count(term: &Term, parents: &mut HashMap<usize, usize>, order: &mut Vec<Term>) {
    let seen = parents.contains_key(&term.address());
    *parents.entry(term.address()).or_insert(0) += 1;
    if seen {
        return;
    }
    term.clone().map_children(&mut |child| {
        count(&child, parents, order);
        child
    });
    order.push(term.clone());
}

fn has_children(term: &Term) -> bool {
    let mut any = false;
    term.clone().map_children(&mut |child| {
        any = true;
        child
    });
    any
}

/// `term` with every shared child replaced by its name. The root keeps its own body.
fn named_copy(
    term: &Term,
    names: &HashMap<usize, usize>,
    root: bool,
    done: &mut HashMap<(usize, bool), Term>,
) -> Term {
    if !root && let Some(&name) = names.get(&term.address()) {
        return Term::new(Shared(name), ());
    }
    if let Some(copy) = done.get(&(term.address(), root)) {
        return copy.clone();
    }
    let copy = term
        .clone()
        .map_children(&mut |child| named_copy(&child, names, false, done));
    done.insert((term.address(), root), copy.clone());
    copy
}

fn cut(mut text: String) -> String {
    if text.len() > MAX_PRINTED {
        let mut end = MAX_PRINTED;
        while !text.is_char_boundary(end) {
            end -= 1;
        }
        text.truncate(end);
        text.push_str(" ..");
    }
    text
}
