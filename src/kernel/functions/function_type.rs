//! Function types (SPEC section 11) and `dom`, `cod` (SPEC section 9.4). `A -> B` is the value of
//! `(_ :: lift A) => B`.

use std::sync::Arc;

use crate::kernel::{
    alternatives::alternatives,
    apply::{Shape, shape},
    builtin::builtin_domain,
    closure::Closure,
    evaluation::{EvalError, evaluate, with_budget},
    number::int_type,
    program::Program,
    repeated::anything,
    sum::{nothing, sum},
    term::Term,
    tuple::{tuple, unit},
};

/// `a -> b`.
pub fn arrow(a: &Term, b: &Term) -> Result<Term, EvalError> {
    let domain = Program::Lift(Arc::new(Program::Constant(a.clone())));
    evaluate(&Program::lambda(domain, Program::Constant(b.clone())), &[])
}

/// `dom function`.
pub fn dom(function: &Term) -> Result<Term, EvalError> {
    each_alternative(
        function,
        &|closure| Ok(closure.domain.clone()),
        &builtin_domain,
    )
}

/// `cod function`.
pub fn cod(function: &Term) -> Result<Term, EvalError> {
    with_budget(|| {
        each_alternative(
            function,
            &|closure| closure.lifted().result_on(&closure.domain),
            &|_| anything(),
        )
    })
}

fn each_alternative(
    function: &Term,
    of_closure: &dyn Fn(&Closure) -> Result<Term, EvalError>,
    of_builtin: &dyn Fn(&[Term]) -> Term,
) -> Result<Term, EvalError> {
    let parts = alternatives(function)
        .iter()
        .map(|alternative| match shape(alternative) {
            Shape::Unit => Ok(unit()),
            Shape::Other => Ok(nothing()),
            Shape::Function(closure) => of_closure(closure),
            Shape::Builtin(_, held) => Ok(of_builtin(held)),
            Shape::Fold(_) | Shape::Unbox | Shape::Many | Shape::Within(_) => Ok(anything()),
            Shape::Nat => Ok(int_type(1)),
            Shape::SideBySide(atoms) => {
                let parts = atoms
                    .iter()
                    .map(|atom| each_alternative(atom, of_closure, of_builtin))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(tuple(&parts)?)
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(sum(&parts)?)
}
