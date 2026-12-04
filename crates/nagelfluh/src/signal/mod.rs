//! Signals: functions of time that need the past. A feature is sampled by `Sample`; a filter
//! over a signal is a `Filtered` node over a module's constant with a `track` realisation,
//! tabulated over the whole track once per edit and read per frame.
//! Knows the kernel, not the residual program.

use std::{
    fmt::{self, Formatter},
    ops::Range,
    sync::Arc,
};

use nagelfluh_module::Type;

use crate::{
    builtin::Builtin,
    kernel::{Checker, Hint, Lam, LamOf, Param, Pi, Symbol, Term, TypeError, num_type},
    module_types::Bridge,
};

/// `Num 1 -> Num 1`: a signal, a function of time in seconds. A term; checking evaluates it.
pub fn signal_type() -> Term {
    let codomain = Term::new(Lam::default(), num_type(1));
    Term::new(Pi::default(), (num_type(1), codomain))
}

/// `(x : domain) => body`, written by the library.
fn typed_lam(domain: Term, body: Term, hint: &Hint) -> Term {
    Term::new(
        LamOf(hint.clone()),
        (domain, Term::new(Lam(hint.clone()), body)),
    )
}

/// A filter applied to its parameters, its signal and a time. Children: the constant's
/// parameters in order (one of them the signal, a function of time), then the time at which the
/// filtered signal is read. Always stuck.
#[derive(Clone, Debug)]
pub struct Filtered {
    pub filter: Arc<Builtin>,
    pub hint: Hint,
}

impl PartialEq for Filtered {
    fn eq(&self, other: &Self) -> bool {
        self.filter.name == other.filter.name
    }
}

impl Filtered {
    /// The position of the signal among the filter's parameters: the one of function type.
    pub fn signal_at(filter: &Builtin) -> Option<usize> {
        filter
            .constant
            .parameters
            .iter()
            .position(|p| matches!(p.ty, Type::Function { .. }))
    }

    /// The kernel types of the parameters, then the time's.
    fn domains(filter: &Builtin) -> Vec<Term> {
        let bridge = Bridge::default();
        let parameters = filter.constant.parameters.iter();
        let declared = parameters.map(|p| bridge.to_kernel(&p.ty).unwrap_or_else(|| num_type(1)));
        declared.chain([num_type(1)]).collect()
    }

    /// The filter as a closed term: its parameters and the time, one at a time.
    pub fn term(filter: Arc<Builtin>, hint: Hint) -> Term {
        let domains = Filtered::domains(&filter);
        let arity = domains.len();
        let names = filter
            .constant
            .parameters
            .iter()
            .map(|p| p.name.clone())
            .chain(["time".to_owned()]);
        let named: Vec<(Term, String)> = domains.into_iter().zip(names).collect();
        let params = (0..arity)
            .rev()
            .map(|k| Term::new(Param(k as i32), ()))
            .collect();
        let node = Term::new(
            Filtered {
                filter,
                hint: hint.clone(),
            },
            params,
        );
        named.into_iter().rev().fold(node, |body, (domain, name)| {
            let hint = Hint {
                name: Some(name.as_str().into()),
                span: hint.span.clone(),
            };
            typed_lam(domain, body, &hint)
        })
    }
}

impl Symbol for Filtered {
    type Children = Vec<Term>;

    /// The declared parameter types, then a `Num 1` time; the result is `Num 1`.
    fn infer(&self, children: &Vec<Term>, cx: &mut Checker) -> Result<Term, TypeError> {
        for (child, domain) in children.iter().zip(Filtered::domains(&self.filter)) {
            cx.check(child, &domain)?;
        }
        Ok(num_type(1))
    }

    fn span(&self) -> Option<Range<usize>> {
        self.hint.span.clone()
    }

    fn display(&self, children: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}(", self.filter.name)?;
        for (i, c) in children.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{c}")?;
        }
        write!(f, ")")
    }
}

/// A feature of the track read at a time. Child: the time. Always stuck.
#[derive(Clone, Debug)]
pub struct Sample {
    pub feature: Arc<str>,
    pub hint: Hint,
}

impl PartialEq for Sample {
    fn eq(&self, other: &Self) -> bool {
        self.feature == other.feature
    }
}

impl Symbol for Sample {
    type Children = Term;

    fn infer(&self, time: &Term, cx: &mut Checker) -> Result<Term, TypeError> {
        cx.check(time, &num_type(1))?;
        Ok(num_type(1))
    }

    fn span(&self) -> Option<Range<usize>> {
        self.hint.span.clone()
    }

    fn display(&self, time: &Term, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}({time})", self.feature)
    }
}

impl Sample {
    /// The feature as a closed term: a function of time.
    pub fn term(feature: &str, hint: Hint) -> Term {
        let node = Term::new(
            Sample {
                feature: feature.into(),
                hint: hint.clone(),
            },
            Term::new(Param(0), ()),
        );
        typed_lam(num_type(1), node, &hint)
    }
}
