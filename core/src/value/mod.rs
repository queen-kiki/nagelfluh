//! Values [22.2]: data, known exactly or only bounded; records that hold functions;
//! alternatives; "or nothing"; and functions: closures, restricted functions, arrow types and
//! some function of a type. Every value can be used as a type. Here: the type and what is
//! asked of a value. Fitting is `fit.rs`, the formers `formers.rs`, the variables around a
//! closure `environment.rs`.

mod environment;
mod fit;
mod formers;

use std::sync::Arc;

use crate::{
    data::{Data, DataError, Label},
    program::{Program, Written},
};

pub use environment::Environment;
pub use fit::{fit, lost, met};

/// A value.
#[derive(PartialEq, Clone, Debug)]
pub enum Value {
    /// Data. `known` says it is exactly `data`; otherwise it is something within `data`: it
    /// is nothing only when `data` is. A run only makes known data; a check gives its inputs
    /// as bounded data.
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
    /// `function` restricted to the type `to`. Made only for a function type that is not a
    /// plain `A -> B`, whose result depends on the argument.
    Cast {
        function: Arc<Value>,
        to: Arc<Value>,
    },
    /// The type `A -> B`.
    Arrow { from: Arc<Value>, to: Arc<Value> },
    /// Some function of the type: nothing else is known of it. Only a check makes it, and a
    /// run where it asks whether a function fits a function type [23.8].
    Some(Arc<Value>),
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

impl Value {
    /// `!`, known.
    pub fn nothing() -> Value {
        Value::known(Data::nothing())
    }

    /// Data known exactly.
    pub fn known(data: Data) -> Value {
        Value::Data { data, known: true }
    }

    /// Something within `data`.
    pub fn within(data: Data) -> Value {
        Value::Data { data, known: false }
    }

    pub fn is_function(&self) -> bool {
        matches!(
            self,
            Value::Closure(_) | Value::Cast { .. } | Value::Arrow { .. } | Value::Some(_)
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

    /// Whether a function is in the value, where applying it can reach one: among its
    /// alternatives or the parts of a pair, not inside a box, which is a constant.
    pub fn takes_arguments(&self) -> bool {
        crate::deep::deep(|| match self {
            Value::Pair(first, second) | Value::Alternatives(first, second) => {
                first.takes_arguments() || second.takes_arguments()
            }
            Value::Maybe(inside) => inside.takes_arguments(),
            value => value.is_function(),
        })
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
            Value::Some(_) => false,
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

    /// Whether the value is certainly something. Data that is not known is something within
    /// its bound [22.5].
    pub fn is_present(&self) -> Result<bool, DataError> {
        match self {
            Value::Data { data, .. } => Ok(!data.holds_nothing()?),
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

    /// Whether the data in the value is certainly something [22.6].
    pub fn data_present(&self) -> Result<bool, DataError> {
        match self {
            Value::Data { data, .. } => Ok(!data.holds_nothing()?),
            Value::Alternatives(first, second) => {
                Ok(first.data_present()? || second.data_present()?)
            }
            _ => Ok(false),
        }
    }

    /// The value, or nothing where it is not known exactly: what is left of something not
    /// known when a part of it was dropped.
    pub fn unless_known(self) -> Value {
        if self.is_known() {
            self
        } else {
            self.or_nothing()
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
            Value::Closure(_) | Value::Cast { .. } | Value::Arrow { .. } | Value::Some(_) => {
                Ok(false)
            }
        }
    }

    /// The value when it is something: of a value that may be nothing, the value [25.7].
    pub fn sure(&self) -> &Value {
        match self {
            Value::Maybe(inside) => inside.sure(),
            value => value,
        }
    }

    /// The functions among the alternatives of the value [23.6].
    pub fn functions(&self) -> Vec<&Value> {
        match self {
            Value::Alternatives(first, second) => {
                let mut functions = first.functions();
                functions.extend(second.functions());
                functions
            }
            Value::Maybe(inside) => inside.functions(),
            value if value.is_function() => vec![value],
            _ => Vec::new(),
        }
    }

    /// The pairs and the boxes among the alternatives of the value [23.6].
    pub fn records(&self) -> Vec<&Value> {
        match self {
            Value::Alternatives(first, second) => {
                let mut records = first.records();
                records.extend(second.records());
                records
            }
            Value::Maybe(inside) => inside.records(),
            value @ (Value::Pair(..) | Value::Box { .. }) => vec![value],
            _ => Vec::new(),
        }
    }

    /// What a function takes. A restricted function takes what both the function and the type
    /// take [22.3]. For a function that may be nothing, that may be nothing too.
    pub fn domain(&self) -> Result<Value, DataError> {
        crate::deep::deep(|| {
            Ok(match self {
                Value::Closure(closure) => closure.domain.clone(),
                Value::Cast { function, to } => fit::narrowed(&function.domain()?, &to.domain()?)?,
                Value::Arrow { from, .. } => from.as_ref().clone(),
                Value::Some(of) => of.domain()?,
                Value::Alternatives(first, second) => {
                    Value::Alternatives(Arc::new(first.domain()?), Arc::new(second.domain()?))
                }
                Value::Maybe(inside) => Value::Maybe(Arc::new(inside.domain()?)),
                _ => Value::nothing(),
            })
        })
    }

    /// Something of this type, not known further: for data, something within it; for a
    /// function type, some function of that type; records and alternatives part by part
    /// [23.5].
    pub fn bounded(&self) -> Result<Value, DataError> {
        crate::deep::deep(|| {
            Ok(match self {
                Value::Data { data, .. } => Value::within(data.clone()),
                Value::Pair(first, second) => first.bounded()?.tuple(second.bounded()?)?,
                Value::Box { label, content } => content.bounded()?.boxed(label.clone()),
                Value::Alternatives(first, second) => first.bounded()?.sum(second.bounded()?),
                Value::Maybe(inside) => inside.bounded()?.or_nothing(),
                Value::Closure(_) | Value::Cast { .. } | Value::Arrow { .. } | Value::Some(_) => {
                    Value::Some(Arc::new(self.clone()))
                }
            })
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
