//! nagelfluh kernel
#![allow(dead_code)]

use std::fmt::{Debug, Display, Formatter};

#[derive(PartialEq, Clone)]
pub struct Term {
    pub kind: TermKind,
}

#[derive(PartialEq, Clone)]
pub enum TermKind {
    Atom(char),
    Param(i32),
    Function { body: Box<Term> },
    Apply { l: Box<Term>, r: Box<Term> },
}

impl Term {
    fn print(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        use TermKind::*;
        match &self.kind {
            Atom(c) => write!(f, "{c}"),
            Param(i) => write!(f, "{}", i),
            Function { body } => {
                write!(f, "(λ. ")?;
                body.print(f)?;
                write!(f, ")")
            }
            Apply { l, r } => {
                write!(f, "[")?;
                l.print(f)?;
                write!(f, " ")?;
                r.print(f)?;
                write!(f, "]")
            }
        }
    }

    fn map_children(self, f: &impl Fn(Self) -> Self) -> Self {
        let kind = match self.kind {
            TermKind::Apply { l, r } => TermKind::Apply {
                l: Box::new(f(*l)),
                r: Box::new(f(*r)),
            },
            TermKind::Function { body } => TermKind::Function {
                body: Box::new(f(*body)),
            },
            leaf => leaf,
        };
        Term { kind }
    }

    /// Adds `d` to every free variable: `Param(i)` with `i >= n_binders`.
    fn shift(self, n_binders: i32, d: i32) -> Self {
        let kind = match self.kind {
            TermKind::Param(i) if i >= n_binders => TermKind::Param(i + d),
            TermKind::Function { body } => TermKind::Function {
                body: Box::new(body.shift(n_binders + 1, d)),
            },
            TermKind::Apply { l, r } => TermKind::Apply {
                l: Box::new(l.shift(n_binders, d)),
                r: Box::new(r.shift(n_binders, d)),
            },
            leaf => leaf,
        };
        Term { kind }
    }

    /// Substitutes `replacement` for `Param(n_binders)` and lowers the variables above it.
    fn replace(self, replacement: &Self, n_binders: i32) -> Self {
        let kind = match self.kind {
            TermKind::Param(i) => {
                if i == n_binders {
                    replacement.clone().shift(0, n_binders).kind
                } else if i > n_binders {
                    TermKind::Param(i - 1)
                } else {
                    TermKind::Param(i)
                }
            }
            TermKind::Function { body } => TermKind::Function {
                body: Box::new(body.replace(replacement, n_binders + 1)),
            },
            TermKind::Apply { l, r } => TermKind::Apply {
                l: Box::new(l.replace(replacement, n_binders)),
                r: Box::new(r.replace(replacement, n_binders)),
            },
            leaf => leaf,
        };
        Term { kind }
    }

    fn red(self) -> Self {
        match self.map_children(&Self::red) {
            Term {
                kind: TermKind::Apply { l, r },
            } => match *l {
                Term {
                    kind: TermKind::Function { body },
                } => (*body).replace(&r, 0).red(),
                l => Term::apply(l, *r),
            },
            t => t,
        }
    }

    pub fn reduce(mut self) -> Self {
        println!("reducing: {self}");
        self = self.red();
        println!("=> {self}");
        self
    }

    pub fn atom(c: char) -> Self {
        Term { kind: TermKind::Atom(c) }
    }

    pub fn param(i: i32) -> Self {
        Term { kind: TermKind::Param(i) }
    }

    pub fn function(body: Self) -> Self {
        Term {
            kind: TermKind::Function { body: Box::new(body) },
        }
    }

    pub fn apply(l: Self, r: Self) -> Self {
        Term {
            kind: TermKind::Apply {
                l: Box::new(l),
                r: Box::new(r),
            },
        }
    }
}

impl Display for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        self.print(f)
    }
}

impl Debug for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        self.print(f)
    }
}
