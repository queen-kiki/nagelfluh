//! Bidirectional type checking. Each symbol states its own typing (`Symbol::infer`,
//! `Symbol::check`, `Symbol::infer_applied`); the checker holds the context those rules read and
//! the operations they share: evaluating a subterm in the context, entering a binder, comparing
//! two types by normalisation by evaluation. Types are values.

use std::{fmt::Display, ops::Range};

use super::{
    eval::{Level, evaluate, read_back_at},
    term::Term,
};

/// What did not check, and where.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
#[error("{message}")]
pub struct TypeError {
    pub message: String,
    pub span: Option<Range<usize>>,
}

/// The context of checking: the type and the value of every variable in scope, innermost last.
/// A λ-bound variable's value is a fresh `Level`; a defined one's is its value.
#[derive(Default)]
pub struct Checker {
    types: Vec<Term>,
    values: Vec<Term>,
    /// Where the node being checked was written, innermost last.
    spans: Vec<Option<Range<usize>>>,
    /// The function that adds two `Nat`s, if a module offers one: the width of a tuple of
    /// variable widths is their sum through it, so it is the same term as `m + n` written.
    nat_add: Option<Term>,
    /// The holes met so far: where each is written and the type expected of it, as shown.
    holes: Vec<(Option<Range<usize>>, String)>,
}

impl Checker {
    pub fn new() -> Self {
        Checker::default()
    }

    /// A checker that adds widths with `add`, a function `Nat -> Nat -> Nat`.
    pub fn with_nat_add(add: Term) -> Self {
        Checker {
            nat_add: Some(add),
            ..Checker::default()
        }
    }

    /// `a + b` for two `Nat` values, if this checker can add.
    pub fn nat_add(&self, a: &Term, b: &Term) -> Option<Term> {
        let add = self.nat_add.as_ref()?;
        let once = Term::new(
            super::function::Apply::default(),
            (add.clone(), [a.clone()]),
        );
        Some(self.evaluate(&Term::new(
            super::function::Apply::default(),
            (once, [b.clone()]),
        )))
    }

    /// The type of `term`, a value.
    pub fn infer(&mut self, term: &Term) -> Result<Term, TypeError> {
        self.spans.push(term.span());
        let result = term.infer_node(self);
        self.spans.pop();
        result
    }

    /// Checks `term` against the type value `expected`.
    pub fn check(&mut self, term: &Term, expected: &Term) -> Result<(), TypeError> {
        self.spans.push(term.span());
        let result = term.check_node(expected, self);
        self.spans.pop();
        result
    }

    /// `term` applied to `arguments`, if its symbol types its applications itself.
    pub fn infer_applied(
        &mut self,
        head: &Term,
        arguments: &[Term],
    ) -> Option<Result<Term, TypeError>> {
        self.spans.push(head.span());
        let result = head.infer_applied(arguments, self);
        self.spans.pop();
        result
    }

    /// The value of `term` in this context.
    pub fn evaluate(&self, term: &Term) -> Term {
        super::eval::session(|| evaluate(term, &self.values))
    }

    /// The number of variables in scope.
    pub fn depth(&self) -> i32 {
        self.values.len() as i32
    }

    /// The type of the variable with de Bruijn index `index`.
    pub fn variable_type(&self, index: i32) -> Option<Term> {
        let at = self.types.len() as i32 - 1 - index;
        usize::try_from(at)
            .ok()
            .and_then(|i| self.types.get(i))
            .cloned()
    }

    /// Runs `inside` with one more variable in scope, of type `ty` and value `value`, or a fresh
    /// variable when `value` is `None`. Hands `inside` the variable's value.
    pub fn under<T>(
        &mut self,
        ty: Term,
        value: Option<Term>,
        inside: impl FnOnce(&mut Self, Term) -> T,
    ) -> T {
        let value = value.unwrap_or_else(|| Term::new(Level(self.depth()), ()));
        self.types.push(ty);
        self.values.push(value.clone());
        let result = inside(self, value);
        self.types.pop();
        self.values.pop();
        result
    }

    /// The values of the variables in scope, innermost last: the environment of a closure made
    /// here.
    pub fn environment(&self) -> Vec<Term> {
        self.values.clone()
    }

    /// A value as a term at this depth.
    pub fn quote(&self, value: &Term) -> Term {
        read_back_at(value, self.depth())
    }

    /// A value as a term at one binder deeper, for the body of a closure made here.
    pub fn quote_under(&self, value: &Term) -> Term {
        read_back_at(value, self.depth() + 1)
    }

    /// Succeeds when the two types are equal: their normal forms are the same term.
    pub fn convert(&self, found: &Term, expected: &Term) -> Result<(), TypeError> {
        if self.quote(found) == self.quote(expected) {
            Ok(())
        } else {
            Err(self.mismatch(&self.show(expected), &self.show(found)))
        }
    }

    /// A type value as printed in a message.
    /// Notes a hole at `span` where `expected` is needed.
    pub fn open(&mut self, span: Option<Range<usize>>, expected: &Term) {
        let shown = self.show(expected);
        self.holes.push((span, shown));
    }

    /// The holes met so far: where each is written and the type expected of it.
    pub fn holes(&self) -> &[(Option<Range<usize>>, String)] {
        &self.holes
    }

    pub fn show(&self, ty: &Term) -> String {
        self.quote(ty).to_string()
    }

    /// "expected X, found Y", at the node being checked.
    pub fn mismatch(&self, expected: &dyn Display, found: &dyn Display) -> TypeError {
        self.error(format!("expected {expected}, found {found}"))
    }

    pub fn cannot_infer(&self, what: &str) -> TypeError {
        self.error(format!("type of {what} unknown; annotate it"))
    }

    pub fn error(&self, message: String) -> TypeError {
        let span = self.spans.iter().rev().flatten().next().cloned();
        TypeError { message, span }
    }
}
