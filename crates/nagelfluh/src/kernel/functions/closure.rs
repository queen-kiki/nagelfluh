//! The function atom (SPEC section 9): a closure, the value of `(x :: D) => e`. It holds the
//! domain's normal form and the body, closed over what it reads from outside
//! (`Program::closed`), and stands for `graph D body` of the Lean model, the set of the
//! function's steps; the kernel never lists the steps. Knows programs, their evaluation and
//! `within`; no other kind of atom.

use std::{
    fmt::{self, Formatter},
    sync::Arc,
};

use crate::kernel::{
    alternatives::within,
    evaluation::{EvalError, evaluate, with_budget},
    findings::quietly,
    fitting::{AtomPart, part},
    lift::{lift_normal_form, lower_normal_form},
    program::{Place, Program, Scope, Written},
    sum::nothing,
    term::{Symbol, Term},
};

/// The symbol of a closure. Two closures are the same atom when domain, body and arguments are
/// equal: functions written alike that read equal values are one.
#[derive(PartialEq, Clone, Debug)]
pub struct Closure {
    /// What the arguments are lifted into: one level above them.
    pub domain: Term,
    /// A program whose one free variable is the parameter, `Variable(0)`; what it reads from
    /// outside is in it (`Program::Captured`).
    pub body: Arc<Program>,
    /// When this closure is the lift of another: that one's domain, which is the whole of what
    /// this closure takes as argument (its arguments `u` have `lift u` in `domain`, and `domain`
    /// is the lift of this). Unknown for a closure made from a lambda.
    pub arguments: Option<Term>,
    /// The names the body was written with, for printing it: those around it, then the
    /// parameter.
    pub scope: Scope,
    /// Where the domain is written, for saying what did not fit it in the program's words.
    pub domain_written_at: Written<Option<Place>>,
}

/// The closure of `(x :: domain) => body`, `body` closed, written with the names `scope`, its
/// domain written at `domain_written_at`.
pub fn closure(
    domain: Term,
    body: Arc<Program>,
    scope: Scope,
    domain_written_at: Option<Place>,
) -> Term {
    Term::new(
        Closure {
            domain,
            body,
            arguments: None,
            scope,
            domain_written_at: Written(domain_written_at),
        },
        (),
    )
}

impl Closure {
    /// The body's value with the parameter standing for `argument` as one whole value.
    pub fn result_on(&self, argument: &Term) -> Result<Term, EvalError> {
        evaluate(&self.body, std::slice::from_ref(argument))
    }

    /// This closure one level up (SPEC section 13): domain lifted, body `up`, which lifts what
    /// it captured.
    pub fn lifted(&self) -> Closure {
        Closure {
            domain: lift_normal_form(&self.domain),
            body: Arc::new(self.body.up()),
            arguments: Some(self.domain.clone()),
            scope: self.scope.clone(),
            domain_written_at: self.domain_written_at,
        }
    }

    /// Whether this closure, read as an arrow, holds `narrower` [11.5]: when this body does not
    /// mention the parameter, `narrower` is within when its domain is within this domain and
    /// its result on all it takes is within this body's value. All `narrower` takes is known
    /// when its body ignores the parameter too (any argument will do) or when it is a lifted
    /// closure (`arguments`). A failed evaluation is "not shown".
    fn holds_as_arrow(&self, narrower: &Closure) -> bool {
        let argument = match (&narrower.arguments, narrower.body.mentions(0)) {
            (_, false) => nothing(),
            (Some(arguments), true) => arguments.clone(),
            (None, true) => return false,
        };
        if self.body.mentions(0) || !within(&narrower.domain, &self.domain) {
            return false;
        }
        quietly(|| {
            with_budget(|| {
                let result = narrower.result_on(&argument)?;
                let bound = self.result_on(&nothing())?;
                Ok(within(&result, &bound))
            })
        })
        .unwrap_or(false)
    }

    /// Whether `narrower` is this function on a narrower domain: the same body, its domain
    /// within this one. Every step of `narrower` is then a step of this closure (`graph_mono` in
    /// `ReducedCore.lean`). A lifted closure may take less than its domain says [9.15], so when
    /// this one is lifted, `narrower` must be lifted too.
    fn holds_as_restriction(&self, narrower: &Closure) -> bool {
        let comparable = self.arguments.is_none() || narrower.arguments.is_some();
        comparable && self.body == narrower.body && within(&narrower.domain, &self.domain)
    }
}

impl Symbol for Closure {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "(:: {}) => {}", self.domain, self.body)
    }

    fn lift(&self, _: &()) -> Option<Term> {
        Some(Term::new(self.lifted(), ()))
    }

    /// This closure one level down: domain lowered, body `down`; what a lift made, lowered
    /// again, is what was lifted.
    fn lower(&self, _: &()) -> Option<Term> {
        let lowered = Closure {
            domain: lower_normal_form(&self.domain)?,
            body: Arc::new(self.body.down()?),
            arguments: None,
            scope: self.scope.clone(),
            domain_written_at: self.domain_written_at,
        };
        Some(Term::new(lowered, ()))
    }

    /// Whether the kernel can show that the closure `other` is within this one; `false` means
    /// "not shown", never "shown not to be". Beyond equality it shows two cases: `other` is this
    /// closure on a narrower domain (`holds_as_restriction`), or this closure is an arrow
    /// (`holds_as_arrow`).
    fn holds(&self, _: &(), other: &Term) -> bool {
        other.get::<Closure>().is_some_and(|(narrower, ())| {
            self.holds_as_restriction(narrower) || self.holds_as_arrow(narrower)
        })
    }

    /// Against a closure `domain` the kernel cannot show `lift self` within: they share nothing
    /// when no argument fits both domains, else unknown. The model would keep exactly the steps
    /// of `self` that fit; the kernel does not build that function.
    fn part_within(&self, _: &(), domain: &Term) -> AtomPart {
        let Some((wider, ())) = domain.get::<Closure>() else {
            return AtomPart::Disjoint;
        };
        match part(&self.domain, &wider.domain) {
            Ok(shared) if shared.exact && shared.term == nothing() => AtomPart::Disjoint,
            _ => AtomPart::Unknown,
        }
    }

    /// Whether a function is in a universe is not specified (SPEC, "Not specified"): on none.
    fn on_level(&self, _: &(), _level: u32) -> bool {
        false
    }
}
