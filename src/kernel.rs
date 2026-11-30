//! nagelfluh kernel
#![allow(dead_code)]

use std::{
    fmt::{Debug, Display, Formatter},
    sync::Arc,
};

use TermKind::*;

type PtrType<T> = Arc<T>;

#[derive(PartialEq, Clone, Debug)]
pub struct TermInfo {
    pub kind: TermKind,
}

#[derive(PartialEq, Clone)]
pub struct Term(Arc<TermInfo>);

#[derive(PartialEq, Clone, Debug)]
pub enum TermKind {
    Atom(char),
    Param(i32),
    Function { body: Term },
    Apply { l: Term, r: Term },
    Tuple(Vec<Term>),
}

impl Term {
    pub fn new(kind: TermKind) -> Self {
        Term(Arc::new(TermInfo { kind }))
    }

    pub fn atom(c: char) -> Self {
        Self::new(Atom(c))
    }

    pub fn param(i: i32) -> Self {
        Self::new(Param(i))
    }

    pub fn function(body: Self) -> Self {
        Self::new(Function { body })
    }

    pub fn apply(l: Self, r: Self) -> Self {
        Self::new(Apply { l, r })
    }

    pub fn tuple(children: Vec<Term>) -> Self {
        Self::new(Tuple(children))
    }

    pub fn kind(&self) -> &TermKind {
        &self.0.kind
    }

    fn map_params(self, n_binders: i32, f: &impl Fn(i32, i32) -> Self) -> Term {
        match self.kind() {
            Apply { l, r } => Self::apply(
                l.clone().map_params(n_binders, f),
                r.clone().map_params(n_binders, f),
            ),
            Function { body } => Self::function(body.clone().map_params(n_binders + 1, f)),
            Param(k) => f(*k, n_binders),
            Atom(_) => self,
            Tuple(children) => Self::tuple(
                children
                    .iter()
                    .map(|c| c.clone().map_params(n_binders, f))
                    .collect(),
            ),
        }
    }

    fn shift(self, n_binders_outside: i32) -> Self {
        self.map_params(0, &|k, n_binders_in| {
            if k >= n_binders_in {
                Self::param(k + n_binders_outside)
            } else {
                Self::param(k)
            }
        })
    }

    /// Substitutes `replacement` for `Param(n_binders)` and lowers the variables above it.
    fn replace(self, replacement: Self) -> Self {
        self.map_params(0, &|k, n_binders| {
            if k == n_binders {
                replacement.clone().shift(n_binders)
            } else if k > n_binders {
                Self::param(k - 1)
            } else {
                Self::param(k)
            }
        })
    }

    pub fn reduce(self) -> Self {
        match self.kind() {
            Apply { l, r } => {
                let (l, r) = (l.clone().reduce(), r.clone().reduce());
                if let Function { body } = l.kind() {
                    body.clone().replace(r.clone()).reduce()
                } else {
                    Self::apply(l, r)
                }
            }
            Atom(_) => self,
            Param(_) => self,
            Function { body } => Self::function(body.clone().reduce()),
            Tuple(children) => Self::tuple(
                children
                    .iter()
                    .map(|c| c.clone().reduce())
                    .collect(),
            ),
        }
    }
}

impl Display for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match &self.0.kind {
            Atom(c) => write!(f, "{c}"),
            Param(i) => write!(f, "{}", i),
            Function { body } => {
                write!(f, "λ. {body}")
            },
            Apply { l, r } => {
                write!(f, "[{l} {r}]")
            },
            Tuple (children) => {
                write!(f,"(")?;
                for (i,c) in children.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f,"{c}")?;
                }
                write!(f,")")
            }
        }
    }
}

impl Debug for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", self.0.kind)
    }
}
