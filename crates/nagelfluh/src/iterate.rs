//! `iterate n f z`: `f` applied `n` times to `z`. Unrolls by reduction when `n` is a whole
//! number; otherwise stays stuck, holding its function, and the lowering makes it a loop.
//! The one builtin that keeps a function child after reduction.

use std::fmt::{self, Formatter};

use crate::{
    builtin::number,
    kernel::{Apply, Float, Hint, Lam, Param, Symbol, Term},
};

/// Counts above this stay a loop instead of being unrolled, so a large literal count does not
/// grow the term without bound.
pub const MAX_UNROLL: f32 = 1024.0;

/// Children `[count, function, initial value]`.
#[derive(PartialEq, Clone, Debug, Default)]
pub struct Iterate(pub Hint);

impl Symbol for Iterate {
    type Children = [Term; 3];

    fn rule(&self, [count, function, init]: [Term; 3]) -> Result<Term, [Term; 3]> {
        let count = count.whnf();
        let n = match number(&count) {
            Some(n) if n >= 0.0 && n.fract() == 0.0 && n <= MAX_UNROLL => n,
            _ => return Err([count, function, init]),
        };
        if n == 0.0 {
            return Ok(init);
        }
        let step = Term::new(Apply::default(), (function.clone(), [init]));
        Ok(Term::new(
            self.clone(),
            [Term::new(Float(n - 1.0), ()), function, step],
        ))
    }

    fn display(&self, [count, function, init]: &[Term; 3], f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "iterate({count}, {function}, {init})")
    }
}

impl Iterate {
    /// `iterate` as a closed term taking its three arguments one at a time.
    pub fn term(hint: Hint) -> Term {
        let param = |k| Term::new(Param(k), ());
        let node = Term::new(Iterate(hint.clone()), [param(2), param(1), param(0)]);
        (0..3).fold(node, |body, _| Term::new(Lam(hint.clone()), body))
    }
}
