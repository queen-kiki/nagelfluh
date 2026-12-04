//! Boxes and records. A box `{e}` is one atom that a tuple's flattening does not look into; a
//! labelled box `label: e` is a box with a name. A tuple whose atoms are labelled boxes is a
//! record. The type of a box is the box of the type, so a record's type is the tuple of its
//! labelled types: `(z: p, dr: 1.0) : (z: Num 3, dr: Num 1)`. Order is part of the type.
//!
//! | rule | |
//! |---|---|
//! | formation | `A : Type` ⊢ `{A} : Type`, `l: A : Type`; a tuple of types is a type |
//! | introduction | `e : A` ⊢ `{e} : {A}`, `l: e : l: A` |
//! | elimination | `t.l` gives the contents of the box labelled `l`; `t.i` gives the atom at position i (a box stays a box, `tuple.rs`); `unbox b` gives a box's contents |
//! | computation | `(.., l: e, ..).l ↦ e`, `unbox {e} ↦ e`, `unbox (l: e) ↦ e` |
//!
//! Two boxes with the same label in one tuple would make a sum; sums are not built, and the
//! checker says so. The lookup of a label is `field`, in one place.

use std::{
    fmt::{self, Formatter},
    ops::Range,
    sync::Arc,
};

use super::{
    check::{Checker, TypeError},
    hint::Hint,
    term::{Symbol, Term},
    tuple::Tup,
    universe::TypeSort,
};

/// `{e}`. Child: the contents.
#[derive(PartialEq, Clone, Debug, Default)]
pub struct Boxed(pub Hint);

impl Symbol for Boxed {
    type Children = [Term; 1];

    fn display(&self, [contents]: &[Term; 1], f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{{{contents}}}")
    }

    /// The box of the contents' type; the box of a type is a type.
    fn infer(&self, [contents]: &[Term; 1], cx: &mut Checker) -> Result<Term, TypeError> {
        let ty = cx.infer(contents)?;
        if ty.get::<TypeSort>().is_some() {
            return Ok(ty);
        }
        Ok(Term::new(Boxed::default(), [ty]))
    }

    fn span(&self) -> Option<Range<usize>> {
        self.0.span.clone()
    }
}

/// `label: e`. Child: the contents.
#[derive(Clone, Debug)]
pub struct Labelled {
    pub label: Arc<str>,
    pub hint: Hint,
}

impl PartialEq for Labelled {
    fn eq(&self, other: &Self) -> bool {
        self.label == other.label
    }
}

impl Symbol for Labelled {
    type Children = [Term; 1];

    fn display(&self, [contents]: &[Term; 1], f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {contents}", self.label)
    }

    /// The labelled box of the contents' type; a labelled type is a type.
    fn infer(&self, [contents]: &[Term; 1], cx: &mut Checker) -> Result<Term, TypeError> {
        let ty = cx.infer(contents)?;
        if ty.get::<TypeSort>().is_some() {
            return Ok(ty);
        }
        Ok(Term::new(self.clone(), [ty]))
    }

    fn span(&self) -> Option<Range<usize>> {
        self.hint.span.clone()
    }
}

/// The contents of a box or a labelled box, if `term` is one.
pub fn box_contents(term: &Term) -> Option<&Term> {
    term.get::<Boxed>()
        .map(|(_, [c])| c)
        .or_else(|| term.get::<Labelled>().map(|(_, [c])| c))
}

/// The atoms of a tuple value or type: its elements, or the one atom it is.
fn atoms(term: &Term) -> Vec<Term> {
    match term.get::<Tup>() {
        Some((_, elements)) => elements.clone(),
        None => vec![term.clone()],
    }
}

/// The contents of the box labelled `label` among the atoms of `term`: the one lookup of a
/// label, for values and types alike.
pub fn field(term: &Term, label: &str) -> Option<Term> {
    atoms(term)
        .into_iter()
        .find_map(|atom| match atom.get::<Labelled>() {
            Some((l, [contents])) if &*l.label == label => Some(contents.clone()),
            _ => None,
        })
}

/// The label that occurs twice among `atoms`, if one does.
pub fn repeated_label(atoms: &[Term]) -> Option<Arc<str>> {
    let labels: Vec<&Arc<str>> = atoms
        .iter()
        .filter_map(|a| a.get::<Labelled>().map(|(l, _)| &l.label))
        .collect();
    labels
        .iter()
        .enumerate()
        .find(|(i, l)| labels[i + 1..].contains(l))
        .map(|(_, l)| (*l).clone())
}

/// `t.label`. Child: the tuple.
#[derive(Clone, Debug)]
pub struct LabelProject {
    pub label: Arc<str>,
    pub hint: Hint,
}

impl PartialEq for LabelProject {
    fn eq(&self, other: &Self) -> bool {
        self.label == other.label
    }
}

impl Symbol for LabelProject {
    type Children = [Term; 1];

    fn rule(&self, [tuple]: [Term; 1]) -> Result<Term, [Term; 1]> {
        field(&tuple.clone().whnf(), &self.label).ok_or([tuple])
    }

    fn display(&self, [tuple]: &[Term; 1], f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{tuple}.{}", self.label)
    }

    fn infer(&self, [tuple]: &[Term; 1], cx: &mut Checker) -> Result<Term, TypeError> {
        let ty = cx.infer(tuple)?;
        field(&ty, &self.label)
            .ok_or_else(|| cx.mismatch(&format!("a record with {}", self.label), &cx.show(&ty)))
    }

    fn span(&self) -> Option<Range<usize>> {
        self.hint.span.clone()
    }
}

/// `unbox b`, a primitive keyword. Child: the box.
#[derive(PartialEq, Clone, Debug, Default)]
pub struct Unbox(pub Hint);

impl Symbol for Unbox {
    type Children = [Term; 1];

    fn rule(&self, [boxed]: [Term; 1]) -> Result<Term, [Term; 1]> {
        box_contents(&boxed.clone().whnf()).cloned().ok_or([boxed])
    }

    fn display(&self, [boxed]: &[Term; 1], f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "unbox {boxed}")
    }

    fn infer(&self, [boxed]: &[Term; 1], cx: &mut Checker) -> Result<Term, TypeError> {
        let ty = cx.infer(boxed)?;
        box_contents(&ty)
            .cloned()
            .ok_or_else(|| cx.mismatch(&"a box", &cx.show(&ty)))
    }

    fn span(&self) -> Option<Range<usize>> {
        self.0.span.clone()
    }
}

/// `unbox` as a closed term, typed when applied.
pub fn unbox_term(hint: Hint) -> Term {
    use super::{function::Lam, param::Param, poly::Poly};
    let node = Term::new(Unbox(hint.clone()), [Term::new(Param(0), ())]);
    Poly::term(
        Arc::new(UnboxTyping),
        Term::new(Lam(hint.clone()), node),
        hint,
    )
}

#[derive(Debug)]
struct UnboxTyping;

impl super::poly::AppliedTyping for UnboxTyping {
    fn name(&self) -> &str {
        "unbox"
    }

    fn arity(&self) -> usize {
        1
    }

    fn infer(&self, arguments: &[Term], cx: &mut Checker) -> Result<Term, TypeError> {
        Unbox::default().infer(&[arguments[0].clone()], cx)
    }
}
