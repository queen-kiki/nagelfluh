//! The seam between evaluation and everything behind it: a value is a number, a tuple of values,
//! a closure, or a neutral (a given, or a builtin, loop, sample or filter applied to values of
//! which at least one is neutral), each with the span it was written at. Values come from
//! checked terms only. The residual program,
//! its evaluator and the WGSL emission see values only through this module; a different kernel
//! provides the same `Value`, `View` and `Neutral`.

use std::{ops::Range, sync::Arc};

use crate::{
    builtin::{Builtin, Prim, number},
    given::{Given, Role},
    iterate::Iterate,
    kernel::{self, Apply, Closure, Project, Term, Tup},
    signal::{Filtered, Sample},
};

pub use crate::kernel::session;

/// A value: the result of evaluating a closed term. Cheap to clone; shared by reference.
#[derive(Clone, Debug)]
pub struct Value(Term);

/// What a value is.
#[derive(Debug)]
pub enum View {
    Number(f32),
    Tuple(Vec<Value>),
    /// A box or a labelled box, and its contents.
    Boxed(Value),
    /// A function, with the name it was written with.
    Closure {
        name: Option<Arc<str>>,
    },
    Neutral(Neutral),
}

/// A value stuck on something known only when the program runs.
#[derive(Debug)]
pub enum Neutral {
    Given(Role),
    Builtin(Arc<Builtin>, Vec<Value>),
    /// A component of a value that is not a tuple: the value and the index.
    Project(Value, Value),
    /// The field with a label of a value that is not a tuple: the value and the label.
    Field(Value, Arc<str>),
    /// `iterate count function init` with a count that is not a whole number.
    Iterate {
        count: Value,
        function: Value,
        init: Value,
    },
    /// A feature read at a time.
    Sample(Arc<str>, Value),
    /// A filter applied to its parameters, a signal and a time, in that order.
    Filtered(Arc<Builtin>, Vec<Value>),
    /// An application whose head is not a function; the head as printed.
    Applied(String),
    /// A knob: its boxed value, whether it is whole, the span of its literal, its overrides.
    Knob {
        value: f32,
        whole: bool,
        span: Option<Range<usize>>,
        overrides: nagelfluh_module::Control,
    },
    /// Anything else, as printed: a string, a value that did not terminate.
    Other(String),
}

impl Value {
    /// Evaluates a closed term. Runs in the current session, or in one of its own.
    pub fn evaluate(term: &Term) -> Value {
        Value(kernel::evaluate_closed(term))
    }

    /// The function applied to `argument`.
    pub fn apply(&self, argument: &Value) -> Value {
        Value(kernel::apply(&self.0, &argument.0))
    }

    pub fn given(role: Role, span: Option<Range<usize>>) -> Value {
        let hint = kernel::Hint { name: None, span };
        Value(Given::term(role, hint))
    }

    /// The tuple of `elements`, flattened as the kernel's tuples are.
    pub fn tuple(elements: Vec<Value>) -> Value {
        let elements = elements.into_iter().map(|v| v.0).collect();
        Value::evaluate(&Term::new(Tup, elements))
    }

    /// The label of a labelled box.
    pub fn label(&self) -> Option<Arc<str>> {
        self.0
            .get::<kernel::Labelled>()
            .map(|(l, _)| l.label.clone())
    }

    /// This box, labelled the same, holding `contents` instead.
    pub fn rebox(&self, contents: Value) -> Value {
        Value(self.0.clone().map_children(&mut |_| contents.0.clone()))
    }

    /// Identifies the value while it is alive: equal for the same shared value.
    pub fn id(&self) -> usize {
        self.0.address()
    }

    /// The value as printed.
    pub fn describe(&self) -> String {
        self.0.to_string()
    }

    pub fn view(&self) -> View {
        let term = &self.0;
        if let Some(x) = number(term) {
            return View::Number(x);
        }
        if let Some((_, elements)) = term.get::<Tup>() {
            return View::Tuple(elements.iter().cloned().map(Value).collect());
        }
        if let Some(contents) = kernel::box_contents(term) {
            return View::Boxed(Value(contents.clone()));
        }
        if let Some((Closure(hint), _)) = term.get::<Closure>() {
            return View::Closure {
                name: hint.name.clone(),
            };
        }
        View::Neutral(self.neutral())
    }

    fn neutral(&self) -> Neutral {
        let term = &self.0;
        let values = |terms: &[Term]| terms.iter().cloned().map(Value).collect();
        if let Some((given, ())) = term.get::<Given>() {
            return Neutral::Given(given.role.clone());
        }
        if let Some((prim, arguments)) = term.get::<Prim>() {
            return Neutral::Builtin(prim.builtin.clone(), values(arguments));
        }
        if let Some((field, [tuple])) = term.get::<kernel::LabelProject>() {
            return Neutral::Field(Value(tuple.clone()), field.label.clone());
        }
        if let Some((_, (tuple, [index]))) = term.get::<Project>() {
            return Neutral::Project(Value(tuple.clone()), Value(index.clone()));
        }
        if let Some((_, [count, function, init])) = term.get::<Iterate>() {
            let [count, function, init] = [count, function, init].map(|t| Value(t.clone()));
            return Neutral::Iterate {
                count,
                function,
                init,
            };
        }
        if let Some((sample, time)) = term.get::<Sample>() {
            return Neutral::Sample(sample.feature.clone(), Value(time.clone()));
        }
        if let Some((filtered, children)) = term.get::<Filtered>() {
            return Neutral::Filtered(filtered.filter.clone(), values(children));
        }
        if let Some((knob, ())) = term.get::<crate::knob::Knob>() {
            let span = knob.hint.span.clone();
            return Neutral::Knob {
                value: knob.value,
                whole: knob.whole,
                span,
                overrides: knob.overrides.clone(),
            };
        }
        if let Some((_, (head, _))) = term.get::<Apply>() {
            return Neutral::Applied(head.to_string());
        }
        Neutral::Other(term.to_string())
    }

    /// Where the value was written, for the symbols that keep it.
    pub fn span(&self) -> Option<Range<usize>> {
        self.0.span()
    }
}
