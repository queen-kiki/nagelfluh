//! Signals: functions of time that need the past. A feature is sampled by `Sample`; a filter
//! over a signal is a `Filtered` node, tabulated over the whole track once per edit and looked
//! up per frame. Filters are an open set: a `Filter` in its own file, listed in `Filters`.
//! Knows the kernel, not the residual program.

mod envelope;
mod smooth;

use std::{
    fmt::{self, Debug, Formatter},
    sync::Arc,
};

use crate::kernel::{Hint, Lam, Param, Symbol, Term};

pub use envelope::Envelope;
pub use smooth::Smooth;

/// A causal filter run over a signal sampled at a fixed step.
pub trait Filter: Debug + Send + Sync {
    fn name(&self) -> &'static str;

    /// Names of the parameters, which come before the signal: `smooth seconds signal`.
    fn parameters(&self) -> &'static [&'static str];

    /// The filtered signal, one value per input sample.
    fn run(&self, parameters: &[f32], input: &[f32], step_seconds: f32) -> Vec<f32>;
}

/// The filters a source can name.
#[derive(Clone, Debug)]
pub struct Filters(Vec<&'static dyn Filter>);

impl Filters {
    pub fn standard() -> Self {
        Filters(vec![&Smooth, &Envelope])
    }

    pub fn with(mut self, filter: &'static dyn Filter) -> Self {
        self.0.push(filter);
        self
    }

    /// The only lookup by name. A later entry shadows an earlier one.
    pub fn get(&self, name: &str) -> Option<&'static dyn Filter> {
        self.0.iter().rev().find(|f| f.name() == name).copied()
    }
}

/// A filter applied to its parameters, a signal and a time. Children: the parameters, then
/// the signal (a function of time), then the time at which the filtered signal is read.
/// Always stuck.
#[derive(Clone, Debug)]
pub struct Filtered {
    pub filter: &'static dyn Filter,
    pub hint: Hint,
}

impl PartialEq for Filtered {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::addr_eq(self.filter, other.filter)
    }
}

impl Symbol for Filtered {
    type Children = Vec<Term>;

    fn display(&self, children: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}(", self.filter.name())?;
        for (i, c) in children.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{c}")?;
        }
        write!(f, ")")
    }
}

impl Filtered {
    /// The filter as a closed term: its parameters, the signal and the time, one at a time.
    pub fn term(filter: &'static dyn Filter, hint: Hint) -> Term {
        let arity = filter.parameters().len() + 2;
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
        (0..arity).fold(node, |body, _| Term::new(Lam(hint.clone()), body))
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
        Term::new(Lam(hint), node)
    }
}
