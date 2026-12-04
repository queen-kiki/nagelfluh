//! A function whose type depends on its arguments' types: a builtin at every width, `iterate`
//! at every state type. It has no type alone; written with all its arguments, its typing rule
//! computes the result type from theirs. Without implicit arguments this is how one `+` serves
//! every width.

use std::{
    fmt::{self, Debug, Formatter},
    ops::Range,
    sync::Arc,
};

use super::{
    check::{Checker, TypeError},
    hint::Hint,
    term::{Symbol, Term},
};

/// The typing rule of a function typed by its applications.
pub trait AppliedTyping: Debug + Send + Sync {
    fn name(&self) -> &str;

    fn arity(&self) -> usize;

    /// The result type of the function applied to exactly `arity` arguments.
    fn infer(&self, arguments: &[Term], cx: &mut Checker) -> Result<Term, TypeError>;
}

/// The function as a term: the typing rule and the λs that compute it. Evaluates to the λs.
#[derive(Clone, Debug)]
pub struct Poly {
    pub typing: Arc<dyn AppliedTyping>,
    pub hint: Hint,
}

impl PartialEq for Poly {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.typing, &other.typing) || self.typing.name() == other.typing.name()
    }
}

impl Symbol for Poly {
    type Children = Term;

    fn rule(&self, function: Term) -> Result<Term, Term> {
        Ok(function)
    }

    fn display(&self, _: &Term, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.typing.name())
    }

    fn infer(&self, _: &Term, cx: &mut Checker) -> Result<Term, TypeError> {
        Err(cx.error(format!(
            "{} needs {} arguments",
            self.typing.name(),
            self.typing.arity()
        )))
    }

    fn infer_applied(
        &self,
        _: &Term,
        arguments: &[Term],
        cx: &mut Checker,
    ) -> Option<Result<Term, TypeError>> {
        let (name, arity) = (self.typing.name(), self.typing.arity());
        if arguments.len() != arity {
            let given = arguments.len();
            return Some(Err(
                cx.error(format!("{name} needs {arity} arguments, given {given}"))
            ));
        }
        Some(self.typing.infer(arguments, cx))
    }

    fn span(&self) -> Option<Range<usize>> {
        self.hint.span.clone()
    }
}

impl Poly {
    pub fn term(typing: Arc<dyn AppliedTyping>, function: Term, hint: Hint) -> Term {
        Term::new(Poly { typing, hint }, function)
    }
}
