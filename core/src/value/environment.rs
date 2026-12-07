//! The values of the variables around a program: what a closure keeps of where it was made.
//! Knows values only as what it holds.

use std::sync::Arc;

use super::Value;
use crate::program::Written;

/// The values of the variables around a program, innermost first.
#[derive(Clone, Debug, Default)]
pub struct Environment(Option<Arc<Frame>>);

/// Frame by frame, and a frame shared by both is equal without looking inside: closures keep
/// environments that share their frames, and comparing each again would take as many steps as
/// there are ways down.
impl PartialEq for Environment {
    fn eq(&self, other: &Self) -> bool {
        let (mut first, mut second) = (self.0.as_ref(), other.0.as_ref());
        loop {
            match (first, second) {
                (None, None) => return true,
                (Some(one), Some(other)) if Arc::ptr_eq(one, other) => return true,
                (Some(one), Some(other)) => {
                    if one.known != other.known || one.value != other.value {
                        return false;
                    }
                    first = one.rest.0.as_ref();
                    second = other.rest.0.as_ref();
                }
                _ => return false,
            }
        }
    }
}

#[derive(Debug)]
struct Frame {
    /// The name the variable was bound by; empty when it has none.
    name: Written<Arc<str>>,
    value: Value,
    rest: Environment,
    /// Whether this value and every value further out is known exactly, worked out once: a
    /// closure keeps an environment that holds closures that keep environments, and asking
    /// each again would take as many steps as there are ways down.
    known: bool,
}

impl Environment {
    /// The environment with `value` as its innermost variable, bound without a name.
    pub fn with(&self, value: Value) -> Environment {
        self.with_named(&Written(Arc::from("")), value)
    }

    /// The environment with `value` as its innermost variable, bound by `name`.
    pub fn with_named(&self, name: &Written<Arc<str>>, value: Value) -> Environment {
        let known = value.is_known() && self.is_known();
        Environment(Some(Arc::new(Frame {
            name: name.clone(),
            value,
            rest: self.clone(),
            known,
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

impl Environment {
    /// The environment with the values at `indices`, counted from the innermost, moved `by`
    /// levels; the frames further out than the outermost of them are shared as they are.
    pub(super) fn shifted_at(
        &self,
        by: crate::data::Level,
        indices: &std::collections::BTreeSet<usize>,
    ) -> Environment {
        let Some(&outermost) = indices.iter().next_back() else {
            return self.clone();
        };
        let mut inner = Vec::new();
        let mut rest = self.clone();
        for index in 0..=outermost {
            let Some(frame) = rest.0.clone() else {
                break;
            };
            let value = match indices.contains(&index) {
                true => frame.value.shifted(by),
                false => frame.value.clone(),
            };
            inner.push((frame.name.clone(), value));
            rest = frame.rest.clone();
        }
        inner
            .into_iter()
            .rev()
            .fold(rest, |rest, (name, value)| rest.with_named(&name, value))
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
        self.0.as_ref().is_none_or(|frame| frame.known)
    }
}
