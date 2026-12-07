//! The values of the variables around a program: what a closure keeps of where it was made.
//! Knows values only as what it holds.

use std::sync::Arc;

use super::Value;
use crate::program::Written;

/// The values of the variables around a program, innermost first.
#[derive(PartialEq, Clone, Debug, Default)]
pub struct Environment(Option<Arc<Frame>>);

#[derive(PartialEq, Debug)]
struct Frame {
    /// The name the variable was bound by; empty when it has none.
    name: Written<Arc<str>>,
    value: Value,
    rest: Environment,
}

impl Environment {
    /// The environment with `value` as its innermost variable, bound without a name.
    pub fn with(&self, value: Value) -> Environment {
        self.with_named(&Written(Arc::from("")), value)
    }

    /// The environment with `value` as its innermost variable, bound by `name`.
    pub fn with_named(&self, name: &Written<Arc<str>>, value: Value) -> Environment {
        Environment(Some(Arc::new(Frame {
            name: name.clone(),
            value,
            rest: self.clone(),
        })))
    }

    /// The name the variable `index` binders out was bound by, when it has one.
    pub fn name_of(&self, index: usize) -> Option<&str> {
        let mut frame = self.0.as_ref()?;
        for _ in 0..index {
            frame = frame.rest.0.as_ref()?;
        }
        Some(&*frame.name.0).filter(|name| !name.is_empty())
    }

    /// The value of the variable `index` binders out.
    pub fn lookup(&self, index: usize) -> Option<&Value> {
        let mut frame = self.0.as_ref()?;
        for _ in 0..index {
            frame = frame.rest.0.as_ref()?;
        }
        Some(&frame.value)
    }
}

impl Drop for Environment {
    /// Frame by frame, so that a long chain of definitions does not overflow the stack.
    fn drop(&mut self) {
        let mut next = self.0.take();
        while let Some(frame) = next.and_then(Arc::into_inner) {
            let mut frame = frame;
            next = frame.rest.0.take();
        }
    }
}

impl Environment {
    /// Whether every value in it is known exactly.
    pub(super) fn is_known(&self) -> bool {
        let mut frame = self.0.as_ref();
        while let Some(this) = frame {
            if !this.value.is_known() {
                return false;
            }
            frame = this.rest.0.as_ref();
        }
        true
    }
}
