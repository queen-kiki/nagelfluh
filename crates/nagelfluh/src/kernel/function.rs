//! Functions: the type former Π, its introduction λ and its elimination, application.
//!
//! | rule | |
//! |---|---|
//! | formation | `A : s1`, `x : A ⊢ B : s2`, `(s1, s2) ↦ s3` in `universe::pi_sort` ⊢ `Π A. B : s3` |
//! | introduction | `x : A ⊢ b : B` ⊢ `λx. b : Π A. B` (checked; `(x : A) => b` also infers) |
//! | elimination | `f : Π A. B`, `a : A` ⊢ `f a : B[a]` |
//! | computation | `(λx. b) a ↦ b` evaluated with `x = a` (a closure entered) |
//!
//! A λ applied directly, `(x => b) a`, is a definition: `a`'s type is inferred and `b` is
//! checked with `x` bound to `a`'s value, so `x => ..` needs no annotation there.
//! A λ evaluates to a `Closure`; `Lam::beta` is substitution, kept for the λ as syntax and used
//! by nothing in evaluation.
//! Over 300 lines: the four rules of one type former and its typing, which belong together.

use std::{
    fmt::{self, Formatter},
    ops::Range,
};

use super::{
    check::{Checker, TypeError},
    elim::{Elim, Intro},
    eval::apply,
    hint::Hint,
    param::Param,
    term::{Symbol, Term},
    universe::pi_sort,
};

/// Π. Children: the domain, then the codomain as a λ over the domain's variable.
#[derive(PartialEq, Clone, Debug, Default)]
pub struct Pi(pub Hint);

impl Symbol for Pi {
    type Children = (Term, Term);

    fn display(&self, (domain, codomain): &(Term, Term), f: &mut Formatter<'_>) -> fmt::Result {
        let body = codomain
            .get::<Lam>()
            .map(|(_, b)| b)
            .or_else(|| codomain.get::<Closure>().map(|(_, (b, _))| b));
        match body {
            Some(body) if !mentions(body, 0) => write!(f, "({domain} -> {body})"),
            Some(body) => write!(f, "(({domain}) -> {body})"),
            None => write!(f, "({domain} -> {codomain})"),
        }
    }

    fn infer(
        &self,
        (domain, codomain): &(Term, Term),
        cx: &mut Checker,
    ) -> Result<Term, TypeError> {
        let domain_sort = cx.infer(domain)?;
        let domain = cx.evaluate(domain);
        let Some((_, body)) = codomain.get::<Lam>() else {
            return Err(cx.error("codomain is not a λ".into()));
        };
        let body = body.clone();
        let codomain_sort = cx.under(domain, None, |cx, _| cx.infer(&body))?;
        pi_sort(&domain_sort, &codomain_sort).ok_or_else(|| {
            cx.mismatch(
                &"a type",
                &format!("{} to {}", cx.show(&domain_sort), cx.show(&codomain_sort)),
            )
        })
    }

    fn span(&self) -> Option<Range<usize>> {
        self.0.span.clone()
    }
}

/// λ. The child is the body. The hint keeps the name it was written with; the de Bruijn index
/// is what counts, so two λs that differ only in their hints are equal.
#[derive(PartialEq, Clone, Debug, Default)]
pub struct Lam(pub Hint);

impl Symbol for Lam {
    type Children = Term;
    const BINDERS: i32 = 1;

    fn display(&self, body: &Term, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "λ. {body}")
    }

    fn infer(&self, _: &Term, cx: &mut Checker) -> Result<Term, TypeError> {
        let name = self.0.name.as_deref().unwrap_or("λ");
        Err(cx.error(format!("type of {name} unknown; write ({name} : type) =>")))
    }

    fn check(&self, body: &Term, expected: &Term, cx: &mut Checker) -> Result<(), TypeError> {
        let Some((_, (domain, codomain))) = expected.get::<Pi>() else {
            return Err(cx.mismatch(&cx.show(expected), &"a function"));
        };
        let (domain, codomain) = (domain.clone(), codomain.clone());
        cx.under(domain, None, |cx, x| cx.check(body, &apply(&codomain, &x)))
    }

    fn span(&self) -> Option<Range<usize>> {
        self.0.span.clone()
    }
}

impl Intro for Lam {
    type Args = [Term; 1];

    /// Beta reduction by substitution.
    fn beta(&self, body: &Term, [argument]: [Term; 1]) -> Result<Term, [Term; 1]> {
        Ok(body.clone().replace(argument))
    }

    fn display_elim(head: &Term, [argument]: &[Term; 1], f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "[{head} {argument}]")
    }

    fn infer_elim(head: &Term, args: &[Term; 1], cx: &mut Checker) -> Result<Term, TypeError> {
        Closure::infer_elim(head, args, cx)
    }
}

/// A λ with its parameter's type, `(x : A) => b`. Children: the type, then the λ. Evaluates to
/// the λ's closure.
#[derive(PartialEq, Clone, Debug, Default)]
pub struct LamOf(pub Hint);

impl Symbol for LamOf {
    type Children = (Term, Term);

    fn rule(&self, (_, lam): (Term, Term)) -> Result<Term, (Term, Term)> {
        Ok(lam)
    }

    fn display(&self, (domain, lam): &(Term, Term), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "({domain}) {lam}")
    }

    fn infer(&self, (domain, lam): &(Term, Term), cx: &mut Checker) -> Result<Term, TypeError> {
        cx.infer(domain)?;
        let domain = cx.evaluate(domain);
        let Some((_, body)) = lam.get::<Lam>() else {
            return Err(cx.error("expected a λ".into()));
        };
        let body = body.clone();
        let codomain = cx.under(domain.clone(), None, |cx, _| {
            let codomain = cx.infer(&body)?;
            Ok(cx.quote(&codomain))
        })?;
        let closure = Term::new(Closure(Hint::default()), (codomain, cx.environment()));
        // The Π keeps the parameter's name, for messages about an argument.
        Ok(Term::new(Pi(self.0.clone()), (domain, closure)))
    }

    fn check(
        &self,
        (domain, lam): &(Term, Term),
        expected: &Term,
        cx: &mut Checker,
    ) -> Result<(), TypeError> {
        let Some((_, (expected_domain, _))) = expected.get::<Pi>() else {
            return Err(cx.mismatch(&cx.show(expected), &"a function"));
        };
        cx.infer(domain)?;
        cx.convert(&cx.evaluate(domain), expected_domain)?;
        cx.check(lam, expected)
    }

    fn span(&self) -> Option<Range<usize>> {
        self.0.span.clone()
    }
}

/// A λ with the environment it was evaluated in: the value of a function. Children: the body,
/// then the environment, innermost binding last.
#[derive(PartialEq, Clone, Debug, Default)]
pub struct Closure(pub Hint);

impl Symbol for Closure {
    type Children = (Term, Vec<Term>);

    fn display(&self, (body, _): &(Term, Vec<Term>), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "closure(λ. {body})")
    }

    fn span(&self) -> Option<Range<usize>> {
        self.0.span.clone()
    }
}

impl Intro for Closure {
    type Args = [Term; 1];

    /// Application: the body, to be evaluated in the environment extended by the argument.
    fn beta(
        &self,
        (body, env): &(Term, Vec<Term>),
        [argument]: [Term; 1],
    ) -> Result<Term, [Term; 1]> {
        let mut env = env.clone();
        env.push(argument);
        Ok(Term::new(Enter(self.0.clone()), (body.clone(), env)))
    }

    fn display_elim(head: &Term, [argument]: &[Term; 1], f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "[{head} {argument}]")
    }

    /// Application's typing: a head that types its own applications (`infer_applied`), a
    /// definition (a λ applied directly), or a function of a Π type.
    fn infer_elim(
        head: &Term,
        [argument]: &[Term; 1],
        cx: &mut Checker,
    ) -> Result<Term, TypeError> {
        let (spine_head, arguments) = spine(head, argument);
        if let Some(result) = cx.infer_applied(&spine_head, &arguments) {
            return result;
        }
        if let Some((_, body)) = head.get::<Lam>() {
            let ty = cx.infer(argument)?;
            let value = cx.evaluate(argument);
            let body = body.clone();
            return cx.under(ty, Some(value), |cx, _| cx.infer(&body));
        }
        let function = cx.infer(head)?;
        let Some((_, (domain, codomain))) = function.get::<Pi>() else {
            return Err(cx.mismatch(&"a function", &cx.show(&function)));
        };
        let (domain, codomain) = (domain.clone(), codomain.clone());
        cx.check(argument, &domain).map_err(|mut error| {
            let named = function.get::<Pi>().and_then(|(pi, _)| pi.0.name.clone());
            if let Some(name) = named.filter(|n| !n.is_empty() && &**n != "_") {
                error.message = format!("{name}: {}", error.message);
            }
            error
        })?;
        Ok(apply(&codomain, &cx.evaluate(argument)))
    }
}

/// The head of a chain of applications and its arguments, first argument first.
fn spine(head: &Term, last: &Term) -> (Term, Vec<Term>) {
    let mut arguments = vec![last.clone()];
    let mut head = head.clone();
    while let Some((_, (inner, [argument]))) = head
        .get::<Apply>()
        .map(|(a, (h, [x]))| (a, (h.clone(), [x.clone()])))
    {
        arguments.insert(0, argument);
        head = inner;
    }
    (head, arguments)
}

/// A closure's body about to be evaluated in its environment. Produced by `Closure::beta`, taken
/// apart by the evaluator; never a value.
#[derive(PartialEq, Clone, Debug, Default)]
pub struct Enter(pub Hint);

impl Symbol for Enter {
    type Children = (Term, Vec<Term>);

    fn display(&self, (body, _): &(Term, Vec<Term>), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "enter(λ. {body})")
    }
}

/// Function application, with children `(function, [argument])`.
pub type Apply = Elim<Closure>;

/// A term with its type, `(term : type)`, as a definition with a stated type is written.
/// Children: the term, then the type. Evaluates to the term.
#[derive(PartialEq, Clone, Debug, Default)]
pub struct Ann(pub Hint);

impl Symbol for Ann {
    type Children = (Term, Term);

    fn rule(&self, (term, _): (Term, Term)) -> Result<Term, (Term, Term)> {
        Ok(term)
    }

    fn display(&self, (term, ty): &(Term, Term), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "({term} : {ty})")
    }

    fn infer(&self, (term, ty): &(Term, Term), cx: &mut Checker) -> Result<Term, TypeError> {
        cx.infer(ty)?;
        let ty = cx.evaluate(ty);
        cx.check(term, &ty)?;
        Ok(ty)
    }

    fn span(&self) -> Option<Range<usize>> {
        self.0.span.clone()
    }
}

/// Whether `term` mentions the variable `index` binders out from it.
fn mentions(term: &Term, index: i32) -> bool {
    if let Some((Param(k), ())) = term.get::<Param>() {
        return *k == index;
    }
    let inner = index + term.binders();
    let mut found = false;
    term.clone().map_children(&mut |child| {
        found = found || mentions(&child, inner);
        child
    });
    found
}
