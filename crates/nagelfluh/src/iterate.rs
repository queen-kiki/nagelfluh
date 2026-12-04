//! `iterate n f z`: `f` applied `n` times to `z`, the non-dependent recursor on `Nat`
//! (`kernel/nat.rs` states its rules). Unrolls by evaluation when `n` is a literal; otherwise
//! stays a neutral holding its function, and the lowering makes it a loop.

use std::{
    fmt::{self, Formatter},
    ops::Range,
    sync::Arc,
};

use crate::{
    builtin::number,
    kernel::{
        AppliedTyping, Apply, Checker, Closure, Hint, Int, Lam, Param, Pi, Poly, Symbol, Term,
        TypeError, nat_type,
    },
};

/// Literal counts above this stay a loop instead of being unrolled: evaluation and the residual
/// program grow with the count, and this bounds both.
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
        if !crate::kernel::unroll_step() {
            return Err([count, function, init]);
        }
        let step = Term::new(Apply::default(), (function.clone(), [init]));
        Ok(Term::new(
            self.clone(),
            [Term::new(Int(n as i64 - 1), ()), function, step],
        ))
    }

    fn span(&self) -> Option<Range<usize>> {
        self.0.span.clone()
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
        let function = (0..3).fold(node, |body, _| Term::new(Lam(hint.clone()), body));
        Poly::term(Arc::new(Typing), function, hint)
    }
}

/// `n : Nat`, `z : A`, `f : A -> A` ⊢ `iterate n f z : A`; `A` is `z`'s type.
#[derive(Debug)]
struct Typing;

impl AppliedTyping for Typing {
    fn name(&self) -> &str {
        "iterate"
    }

    fn arity(&self) -> usize {
        3
    }

    fn infer(&self, arguments: &[Term], cx: &mut Checker) -> Result<Term, TypeError> {
        let [count, function, init] = arguments else {
            return Err(cx.error("iterate needs 3 arguments".into()));
        };
        cx.check(count, &nat_type())?;
        let state = cx.infer(init)?;
        let codomain = Term::new(
            Closure(Hint::default()),
            (cx.quote_under(&state), cx.environment()),
        );
        let step = Term::new(Pi::default(), (state.clone(), codomain));
        cx.check(function, &step)?;
        Ok(state)
    }
}
