//! The names a source can use without binding them: the givens `p` and `t`, the features of the
//! track, `iterate`, the filters and the builtins. Each name stands for a closed term.
//! Knows the symbols, not the syntax.

use std::ops::Range;

use crate::{
    builtin::Builtins,
    given::{Given, Role},
    iterate::Iterate,
    kernel::{Hint, Term},
    signal::{Filtered, Filters, Sample},
};

/// The position, a tuple of three floats.
pub const POSITION: &str = "p";
/// The time of the frame in seconds.
pub const TIME: &str = "t";
pub const ITERATE: &str = "iterate";

/// What the free names of a source resolve to.
#[derive(Clone, Debug)]
pub struct Environment {
    pub builtins: Builtins,
    pub filters: Filters,
    /// Names of the features of the track, each a function of time in seconds.
    pub features: Vec<String>,
}

impl Environment {
    /// The standard builtins and filters and the given features.
    pub fn new(features: &[String]) -> Self {
        Environment {
            builtins: Builtins::standard(),
            filters: Filters::standard(),
            features: features.to_vec(),
        }
    }

    /// The term a free name stands for, written at `span`.
    pub fn lookup(&self, name: &str, span: Range<usize>) -> Option<Term> {
        let hint = Hint::new(name, span);
        match name {
            POSITION => return Some(Given::position(hint)),
            TIME => return Some(Given::term(Role::Time, hint)),
            ITERATE => return Some(Iterate::term(hint)),
            _ => {}
        }
        if self.features.iter().any(|f| f == name) {
            return Some(Sample::term(name, hint));
        }
        if let Some(filter) = self.filters.get(name) {
            return Some(Filtered::term(filter, hint));
        }
        self.builtins.get(name).map(|b| b.term(hint))
    }
}
