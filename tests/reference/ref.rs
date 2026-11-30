//! Reference implementation, kept as the oracle for the rewrite.
#![allow(dead_code)]

use std::{
    fmt::{Debug, Display, Formatter},
};

#[derive(PartialEq, Clone)]
pub enum Term {
    Atom(char),
    Param(i32),
    Function { body: Box<Term> },
    Apply { l: Box<Term>, r: Box<Term> },
}

impl Term {
    fn print(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Term::Atom(c) => write!(f, "{c}"),
            Term::Param(i) => write!(f, "{}", i),
            Term::Function { body } => {
                write!(f, "(λ. ")?;
                body.print(f)?;
                write!(f, ")")
            }
            Term::Apply { l, r } => {
                write!(f, "[")?;
                l.print(f)?;
                write!(f, " ")?;
                r.print(f)?;
                write!(f, "]")
            }
        }
    }

    fn map_children(self, f: &impl Fn(Self) -> Self) -> Self {
        match self {
            Term::Apply { l, r } => Term::Apply {
                l: Box::new(f(*l)),
                r: Box::new(f(*r)),
            },
            Term::Function { body } => Term::Function {
                body: Box::new(f(*body)),
            },
            leaf => leaf,
        }
    }

    fn shift(self, n_binders: i32, d: i32) -> Self {
        match self {
            Term::Param(i) if i >= n_binders => Term::Param(i + d), // only shift free variables
            Term::Function{body} => Term::Function{body: Box::new(body.shift(n_binders+1, d))},
            Term::Apply { l, r } => Term::Apply {
                l: Box::new(l.shift(n_binders, d)),
                r: Box::new(r.shift(n_binders, d)),
            },
            x=> x,
        }
    }

    fn replace(self, replacement: &Self, n_binders: i32) -> Self {

  
        let t = match self {
            Term::Param(i) => {
                if i == n_binders {
                    replacement.clone().shift(0, n_binders)
                } else if i > n_binders {
                    Term::Param(i-1)
                } else {
                    Term::Param(i)
                }
            }
            Term::Function { body } => Term::Function {
                body: Box::new(body.replace(&replacement.clone(), n_binders + 1)),
            },
            Term::Apply { l, r } => Term::Apply {
                l: Box::new(l.replace(&replacement, n_binders)),
                r: Box::new(r.replace(replacement, n_binders)),
            },
            x => x,
        };

        t
    }

    fn red(self) -> Self {
        match self.map_children(&Self::red) {
            Term::Apply { ref l, r } if let Term::Function { ref body } = **l => {
                body.clone().replace(&r, 0).red()
            },
            x => x,
        }
    }

    pub fn reduce(mut self) -> Self {
        println!("reducing: {self}");
        self = self.red();
        println!("=> {self}");
        self
    }

    fn atom(c: char) -> Box<Self> {
        Box::new(Term::Atom(c))
    }

    fn param(i: i32) -> Box<Self> {
        Box::new(Term::Param(i))
    }

    fn function(body: Box<Term>) -> Box<Self> {
        Box::new(Term::Function { body })
    }

    fn apply(l: Box<Term>, r: Box<Term>) -> Box<Self> {
        Box::new(Term::Apply { l, r })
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
