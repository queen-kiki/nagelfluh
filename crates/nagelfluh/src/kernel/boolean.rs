//! Booleans: `Bool`, `true`, `false`, and `if c a b`.
//!
//! | rule | |
//! |---|---|
//! | formation | `Bool : Type` |
//! | introduction | `true, false : Bool` |
//! | elimination | `c : Bool`, `a : A`, `b : A` ⊢ `if c a b : A` |
//! | computation | `if true a b ↦ a`, `if false a b ↦ b` |

use std::fmt::{self, Formatter};

use super::{
    check::{Checker, TypeError},
    term::{Symbol, Term},
    universe::type_sort,
};

#[derive(PartialEq, Clone, Debug)]
pub struct BoolType;

impl Symbol for BoolType {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "Bool")
    }

    fn infer(&self, _: &(), _: &mut Checker) -> Result<Term, TypeError> {
        Ok(type_sort())
    }
}

#[derive(PartialEq, Clone, Debug)]
pub struct Truth(pub bool);

impl Symbol for Truth {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }

    fn infer(&self, _: &(), _: &mut Checker) -> Result<Term, TypeError> {
        Ok(Term::new(BoolType, ()))
    }
}

/// `if`. Children: the condition and the two branches. Typed when written whole.
#[derive(PartialEq, Clone, Debug)]
pub struct If;

impl Symbol for If {
    type Children = [Term; 3];

    fn rule(&self, [condition, yes, no]: [Term; 3]) -> Result<Term, [Term; 3]> {
        match condition.get::<Truth>() {
            Some((Truth(true), ())) => Ok(yes),
            Some((Truth(false), ())) => Ok(no),
            None => Err([condition, yes, no]),
        }
    }

    fn display(&self, [c, a, b]: &[Term; 3], f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "if({c}, {a}, {b})")
    }

    fn infer(&self, [condition, yes, no]: &[Term; 3], cx: &mut Checker) -> Result<Term, TypeError> {
        cx.check(condition, &Term::new(BoolType, ()))?;
        let ty = cx.infer(yes)?;
        cx.check(no, &ty)?;
        Ok(ty)
    }
}

/// `if` as a closed term taking its three arguments one at a time, typed when applied to all.
pub fn if_term(hint: super::hint::Hint) -> Term {
    use super::{function::Lam, param::Param, poly::Poly};
    let param = |k| Term::new(Param(k), ());
    let node = Term::new(If, [param(2), param(1), param(0)]);
    let function = (0..3).fold(node, |body, _| Term::new(Lam(hint.clone()), body));
    Poly::term(std::sync::Arc::new(IfTyping), function, hint)
}

#[derive(Debug)]
struct IfTyping;

impl super::poly::AppliedTyping for IfTyping {
    fn name(&self) -> &str {
        "if"
    }

    fn arity(&self) -> usize {
        3
    }

    fn infer(&self, arguments: &[Term], cx: &mut Checker) -> Result<Term, TypeError> {
        If.infer(
            &[
                arguments[0].clone(),
                arguments[1].clone(),
                arguments[2].clone(),
            ],
            cx,
        )
    }
}
