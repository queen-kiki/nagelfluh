//! Function types (SPEC section 11) and `dom`, `cod` (SPEC section 9.4). `A -> B` is the value of
//! `(_ :: lift A) => B`, a closure one level up whose body ignores its parameter; `f :: A -> B`
//! is then `::` as for every term, and `within` decides it by the arrow case of the closure.
//! `dom` is the written domain: the model's `dom` is what a function actually asks for, which is
//! within it [9.24]. A builtin's `dom` is what its next parameter takes on the level of what it
//! holds; its `cod` is not computed and is `Any`. Knows closures and the shapes of a function position.

use std::sync::Arc;

use crate::kernel::{
    alternatives::alternatives,
    anything::anything,
    apply::{Shape, shape},
    builtin::{Builtin, builtin_domain},
    closure::Closure,
    evaluation::{EvalError, evaluate, with_budget},
    number::int_type,
    program::Program,
    sum::{nothing, sum},
    term::Term,
    tuple::{tuple, unit},
};

/// `a -> b`.
pub fn arrow(a: &Term, b: &Term) -> Result<Term, EvalError> {
    let domain = Program::Lift(Arc::new(Program::Constant(a.clone())));
    evaluate(&Program::lambda(domain, Program::Constant(b.clone())), &[])
}

/// `dom function`: of a closure its written domain; of a sum the sum [9.22]; of a tuple the
/// tuple [9.23]; of `()`, `()`; of any other atom `!`.
pub fn dom(function: &Term) -> Result<Term, EvalError> {
    each_alternative(
        function,
        &|closure| Ok(closure.domain.clone()),
        &builtin_domain,
        &|held| {
            if held.is_empty() {
                int_type(1)
            } else {
                anything()
            }
        },
    )
}

/// `cod function`: of a closure its lift applied to its whole domain, the body one level up on
/// the domain; of a sum the sum [9.22]; of a tuple the tuple [9.23]; of `()`, `()`; of any other
/// atom `!`.
pub fn cod(function: &Term) -> Result<Term, EvalError> {
    with_budget(|| {
        each_alternative(
            function,
            &|closure| closure.lifted().result_on(&closure.domain),
            &|_, _| anything(),
            &|_| anything(),
        )
    })
}

fn each_alternative(
    function: &Term,
    of_closure: &dyn Fn(&Closure) -> Result<Term, EvalError>,
    of_builtin: &dyn Fn(&Builtin, &[Term]) -> Term,
    of_iterate: &dyn Fn(&[Term]) -> Term,
) -> Result<Term, EvalError> {
    let parts = alternatives(function)
        .iter()
        .map(|alternative| match shape(alternative) {
            Shape::Unit => Ok(unit()),
            Shape::Other => Ok(nothing()),
            Shape::Function(closure) => of_closure(closure),
            Shape::Builtin(builtin, held) => Ok(of_builtin(builtin, held)),
            Shape::Iterate(held) => Ok(of_iterate(held)),
            Shape::SideBySide(atoms) => {
                let parts = atoms
                    .iter()
                    .map(|atom| each_alternative(atom, of_closure, of_builtin, of_iterate))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(tuple(&parts)?)
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(sum(&parts)?)
}
