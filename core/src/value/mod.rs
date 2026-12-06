//! Values [22.2]: data, known exactly or only bounded; records that hold functions;
//! alternatives; "or nothing"; and functions: closures, restricted functions and arrow types.
//! Every value can be used as a type. Here: the type and what is asked of a value. Fitting is
//! `fit.rs`, the formers `formers.rs`.

mod fit;
mod formers;

use std::sync::Arc;

use crate::{
    data::{Data, DataError, Label},
    program::{Program, Written},
};

pub use fit::{fit, lost};

/// A value.
#[derive(PartialEq, Clone, Debug)]
pub enum Value {
    /// Data. `known` says it is exactly `data`; otherwise it is some value within `data`. A
    /// run only makes known data; a check gives its inputs as bounded data.
    Data { data: Data, known: bool },
    /// A tuple with a function in it.
    Pair(Arc<Value>, Arc<Value>),
    /// A box with a function in it.
    Box { label: Label, content: Arc<Value> },
    /// `a | b`, when a side is not data.
    Alternatives(Arc<Value>, Arc<Value>),
    /// The value, or nothing. Only a check makes it.
    Maybe(Arc<Value>),
    /// The value of a lambda.
    Closure(Arc<Closure>),
    /// `function` restricted to the type `to`.
    Cast {
        function: Arc<Value>,
        to: Arc<Value>,
    },
    /// The type `A -> B`.
    Arrow { from: Arc<Value>, to: Arc<Value> },
}

/// The value of a lambda: its domain, its body, and the values it was made among.
#[derive(PartialEq, Clone, Debug)]
pub struct Closure {
    /// The name the parameter was written with.
    pub parameter: Written<Arc<str>>,
    pub domain: Value,
    pub body: Arc<Program>,
    pub environment: Environment,
}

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

impl Value {
    /// `!`, known.
    pub fn nothing() -> Value {
        Value::known(Data::nothing())
    }

    /// Data known exactly.
    pub fn known(data: Data) -> Value {
        Value::Data { data, known: true }
    }

    /// Some value within `data`.
    pub fn within(data: Data) -> Value {
        Value::Data { data, known: false }
    }

    pub fn is_function(&self) -> bool {
        matches!(
            self,
            Value::Closure(_) | Value::Cast { .. } | Value::Arrow { .. }
        )
    }

    /// Whether a part of the value is a function.
    pub fn has_function(&self) -> bool {
        match self {
            Value::Alternatives(first, second) => first.has_function() || second.has_function(),
            Value::Maybe(inside) => inside.has_function(),
            value => value.is_function(),
        }
    }

    /// Whether every part of the value is known exactly.
    pub fn is_known(&self) -> bool {
        crate::deep::deep(|| match self {
            Value::Data { known, .. } => *known,
            Value::Pair(first, second) | Value::Alternatives(first, second) => {
                first.is_known() && second.is_known()
            }
            Value::Box { content, .. } => content.is_known(),
            Value::Maybe(_) => false,
            Value::Closure(closure) => closure.domain.is_known() && closure.environment.is_known(),
            Value::Cast { function, to } => function.is_known() && to.is_known(),
            Value::Arrow { from, to } => from.is_known() && to.is_known(),
        })
    }

    /// Whether the value is nothing.
    pub fn is_absent(&self) -> Result<bool, DataError> {
        match self {
            Value::Data { data, .. } => data.holds_nothing(),
            Value::Alternatives(first, second) => Ok(first.is_absent()? && second.is_absent()?),
            Value::Maybe(inside) => inside.is_absent(),
            _ => Ok(false),
        }
    }

    /// Whether the value is certainly something.
    pub fn is_present(&self) -> Result<bool, DataError> {
        match self {
            Value::Data { data, known } => Ok(*known && !data.holds_nothing()?),
            Value::Alternatives(first, second) => Ok(first.is_present()? || second.is_present()?),
            Value::Maybe(_) => Ok(false),
            _ => Ok(true),
        }
    }

    /// The data in the value: all its alternatives that are data.
    pub fn data_part(&self) -> Data {
        match self {
            Value::Data { data, .. } => data.clone(),
            Value::Alternatives(first, second) => first.data_part().sum(&second.data_part()),
            Value::Maybe(inside) => inside.data_part(),
            _ => Data::nothing(),
        }
    }

    /// Whether the data in the value is known exactly.
    pub fn data_known(&self) -> bool {
        match self {
            Value::Data { known, .. } => *known,
            Value::Alternatives(first, second) => first.data_known() && second.data_known(),
            Value::Maybe(_) => false,
            _ => true,
        }
    }

    /// Whether a part of the value is something and not data.
    pub fn has_more_than_data(&self) -> bool {
        match self {
            Value::Data { .. } => false,
            Value::Alternatives(first, second) => {
                first.has_more_than_data() || second.has_more_than_data()
            }
            Value::Maybe(inside) => inside.has_more_than_data(),
            _ => true,
        }
    }

    /// Whether a part of the value is something and not a function.
    pub fn has_more_than_functions(&self) -> Result<bool, DataError> {
        match self {
            Value::Data { data, .. } => Ok(!data.holds_nothing()?),
            Value::Alternatives(first, second) => {
                Ok(first.has_more_than_functions()? || second.has_more_than_functions()?)
            }
            Value::Maybe(inside) => inside.has_more_than_functions(),
            Value::Pair(..) | Value::Box { .. } => Ok(true),
            Value::Closure(_) | Value::Cast { .. } | Value::Arrow { .. } => Ok(false),
        }
    }

    /// The value when it is something: of a value that may be nothing, the value [25.7].
    pub fn sure(&self) -> &Value {
        match self {
            Value::Maybe(inside) => inside.sure(),
            value => value,
        }
    }

    /// What a function takes. For a function that may be nothing, that may be nothing too.
    pub fn domain(&self) -> Value {
        match self {
            Value::Closure(closure) => closure.domain.clone(),
            Value::Cast { to, .. } => to.domain(),
            Value::Arrow { from, .. } => from.as_ref().clone(),
            Value::Alternatives(first, second) => {
                Value::Alternatives(Arc::new(first.domain()), Arc::new(second.domain()))
            }
            Value::Maybe(inside) => Value::Maybe(Arc::new(inside.domain())),
            _ => Value::nothing(),
        }
    }

    /// Some value of this type: its data no longer known exactly, its functions as they are
    /// [28.1].
    pub fn bounded(&self) -> Value {
        crate::deep::deep(|| match self {
            Value::Data { data, .. } => Value::within(data.clone()),
            Value::Pair(first, second) => {
                Value::Pair(Arc::new(first.bounded()), Arc::new(second.bounded()))
            }
            Value::Box { label, content } => Value::Box {
                label: label.clone(),
                content: Arc::new(content.bounded()),
            },
            Value::Alternatives(first, second) => {
                Value::Alternatives(Arc::new(first.bounded()), Arc::new(second.bounded()))
            }
            Value::Maybe(inside) => Value::Maybe(Arc::new(inside.bounded())),
            Value::Closure(_) | Value::Cast { .. } | Value::Arrow { .. } => self.clone(),
        })
    }

    /// The value, or nothing.
    pub fn or_nothing(self) -> Value {
        match self {
            Value::Maybe(_) => self,
            value => Value::Maybe(Arc::new(value)),
        }
    }
}

impl Environment {
    fn is_known(&self) -> bool {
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
