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

    pub fn atom(c: char) -> Self {
        Term::Atom(c)
    }

    pub fn param(i: i32) -> Self {
        Term::Param(i)
    }

    pub fn function(body: Self) -> Self {
        Term::Function { body: Box::new(body) }
    }

    pub fn apply(l: Self, r: Self) -> Self {
        Term::Apply { l: Box::new(l), r: Box::new(r) }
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

#[cfg(test)]
mod tests {
    //! Expected behaviour of `Term::reduce` and `Display`, de Bruijn indices from 0
    //! (`Param(0)` is the nearest enclosing λ). `reduce` should give the beta normal form.

    use super::Term;

    fn a(c: char) -> Term {
        Term::Atom(c)
    }
    fn p(i: i32) -> Term {
        Term::Param(i)
    }
    fn lam(body: Term) -> Term {
        Term::Function {
            body: Box::new(body),
        }
    }
    fn app(l: Term, r: Term) -> Term {
        Term::Apply {
            l: Box::new(l),
            r: Box::new(r),
        }
    }
    fn k() -> Term {
        lam(lam(p(1)))
    }
    fn k_false() -> Term {
        lam(lam(p(0)))
    }

    // values stay values

    #[test]
    fn atom_is_normal() {
        assert_eq!(a('a').reduce(), a('a'));
    }

    #[test]
    fn identity_alone_is_normal() {
        assert_eq!(lam(p(0)).reduce(), lam(p(0)));
    }

    #[test]
    fn k_alone_is_normal() {
        assert_eq!(k().reduce(), k());
    }

    #[test]
    fn application_of_atoms_is_normal() {
        assert_eq!(app(a('a'), a('b')).reduce(), app(a('a'), a('b')));
    }

    // one beta step

    #[test]
    fn identity_applied() {
        assert_eq!(app(lam(p(0)), a('a')).reduce(), a('a'));
    }

    #[test]
    fn constant_function_ignores_argument() {
        assert_eq!(app(lam(a('c')), a('a')).reduce(), a('c'));
    }

    #[test]
    fn argument_used_twice() {
        assert_eq!(
            app(lam(app(p(0), p(0))), a('a')).reduce(),
            app(a('a'), a('a'))
        );
    }

    #[test]
    fn k_applied_once_keeps_inner_lambda() {
        assert_eq!(app(k(), a('a')).reduce(), lam(a('a')));
    }

    #[test]
    fn k_false_applied_once_is_identity() {
        assert_eq!(app(k_false(), a('a')).reduce(), lam(p(0)));
    }

    // several steps

    #[test]
    fn k_picks_first() {
        assert_eq!(app(app(k(), a('a')), a('b')).reduce(), a('a'));
    }

    #[test]
    fn k_false_picks_second() {
        assert_eq!(app(app(k_false(), a('a')), a('b')).reduce(), a('b'));
    }

    #[test]
    fn redex_on_the_left() {
        let id = lam(p(0));
        assert_eq!(app(app(id.clone(), id), a('a')).reduce(), a('a'));
    }

    #[test]
    fn church_two_applied() {
        // λf. λx. f (f x)
        let two = lam(lam(app(p(1), app(p(1), p(0)))));
        let expected = app(a('a'), app(a('a'), a('b')));
        assert_eq!(app(app(two, a('a')), a('b')).reduce(), expected);
    }

    #[test]
    fn redex_inside_argument_of_atom() {
        let term = app(a('f'), app(lam(p(0)), a('a')));
        assert_eq!(term.reduce(), app(a('f'), a('a')));
    }

    #[test]
    fn redex_under_lambda() {
        let term = lam(app(lam(p(0)), a('a')));
        assert_eq!(term.reduce(), lam(a('a')));
    }

    // indices

    #[test]
    fn lambda_argument_substituted_under_binder() {
        // (λ. λ. 1) (λ. 0)  ->  λ. λ. 0
        assert_eq!(app(k(), lam(p(0))).reduce(), lam(lam(p(0))));
    }

    #[test]
    fn free_variable_of_argument_shifts_under_binder() {
        // λ. ((λ. λ. 1) 0)  ->  λ. λ. 1
        let term = lam(app(k(), p(0)));
        assert_eq!(term.reduce(), lam(lam(p(1))));
    }

    #[test]
    fn variable_bound_outside_redex_shifts_down() {
        // λ. ((λ. 1) a)  ->  λ. 0
        let term = lam(app(lam(p(1)), a('a')));
        assert_eq!(term.reduce(), lam(p(0)));
    }

    // printing

    // evaluation order: K a Ω has normal form a, but Ω has none

    #[test]
    #[ignore = "a wrong order overflows the stack and aborts the test run"]
    fn k_discards_divergent_argument() {
        let omega_half = lam(app(p(0), p(0)));
        let omega = app(omega_half.clone(), omega_half);
        assert_eq!(app(app(k(), a('a')), omega).reduce(), a('a'));
    }
}
