//! The formers on values: `,`, `|`, boxes and what is taken out of them. On data they are the
//! formers of data. A side that is not data makes a record or alternatives; "or nothing" and
//! alternatives pass through [22.8]. A record is strict: with a part that is nothing it is
//! nothing [22.11].

use std::sync::Arc;

use super::Value;
use crate::data::{DataError, Label};

impl Value {
    /// `a | b`; `a | !` is `a` [2.6].
    pub fn sum(self, other: Value) -> Value {
        let nothing =
            |value: &Value| matches!(value, Value::Data { data, known: true } if data.is_nothing());
        match (self, other) {
            (first, second) if nothing(&second) => first,
            (first, second) if nothing(&first) => second,
            (
                Value::Data { data, known },
                Value::Data {
                    data: more,
                    known: also,
                },
            ) => Value::Data {
                data: data.sum(&more),
                known: known && also,
            },
            (first, second) => Value::Alternatives(Arc::new(first), Arc::new(second)),
        }
    }

    /// `a, b`
    pub fn tuple(self, other: Value) -> Result<Value, DataError> {
        Ok(match (self, other) {
            (
                Value::Data { data, known },
                Value::Data {
                    data: more,
                    known: also,
                },
            ) => Value::Data {
                data: data.tuple(&more)?,
                known: known && also,
            },
            (Value::Maybe(inside), other) => inside.as_ref().clone().tuple(other)?.or_nothing(),
            (first, Value::Maybe(inside)) => first.tuple(inside.as_ref().clone())?.or_nothing(),
            (Value::Alternatives(first, second), other) => {
                let first = first.as_ref().clone().tuple(other.clone())?;
                first.sum(second.as_ref().clone().tuple(other)?)
            }
            (first, Value::Alternatives(second, third)) => {
                let second = first.clone().tuple(second.as_ref().clone())?;
                second.sum(first.tuple(third.as_ref().clone())?)
            }
            (first, second) => strict_pair(first, second)?,
        })
    }

    /// `{content}`, or `label: content`
    pub fn boxed(self, label: Label) -> Value {
        match self {
            Value::Data { data, known } => Value::Data {
                data: data.boxed(label),
                known,
            },
            Value::Maybe(inside) => inside.as_ref().clone().boxed(label).or_nothing(),
            Value::Alternatives(first, second) => {
                let first = first.as_ref().clone().boxed(label.clone());
                first.sum(second.as_ref().clone().boxed(label))
            }
            content => Value::Box {
                label,
                content: Arc::new(content),
            },
        }
    }

    /// What the boxes labelled `label` hold, anywhere in a tuple of the value.
    pub fn got(&self, label: &Label) -> Result<Value, DataError> {
        Ok(match self {
            Value::Data { data, known } => Value::Data {
                data: data.got(label)?,
                known: *known,
            },
            Value::Maybe(inside) => inside.got(label)?.or_nothing(),
            Value::Alternatives(first, second) => first.got(label)?.sum(second.got(label)?),
            Value::Pair(first, second) => first.got(label)?.sum(second.got(label)?),
            Value::Box {
                label: has,
                content,
            } if has == label => content.as_ref().clone(),
            _ => Value::nothing(),
        })
    }

    /// What the value holds when it is one box labelled `label`.
    pub fn unboxed(&self, label: &Label) -> Result<Value, DataError> {
        Ok(match self {
            Value::Data { data, known } => Value::Data {
                data: data.unboxed(label)?,
                known: *known,
            },
            Value::Maybe(inside) => inside.unboxed(label)?.or_nothing(),
            Value::Alternatives(first, second) => first.unboxed(label)?.sum(second.unboxed(label)?),
            Value::Box {
                label: has,
                content,
            } if has == label => content.as_ref().clone(),
            _ => Value::nothing(),
        })
    }

    /// `t.index`: the atom at position `index` of each tuple of data.
    pub fn projected(&self, index: usize) -> Result<Value, DataError> {
        Ok(match self {
            Value::Data { data, known } => Value::Data {
                data: data.projected(index)?,
                known: *known,
            },
            Value::Maybe(inside) => inside.projected(index)?.or_nothing(),
            Value::Alternatives(first, second) => {
                first.projected(index)?.sum(second.projected(index)?)
            }
            _ => Value::nothing(),
        })
    }

    /// The value moved `by` levels [22.10].
    pub fn shifted(&self, by: crate::data::Level) -> Value {
        crate::deep::deep(|| {
            let moved = |value: &Arc<Value>| Arc::new(value.shifted(by));
            match self {
                Value::Data { data, known } => Value::Data {
                    data: data.shifted(by),
                    known: *known,
                },
                Value::Pair(first, second) => Value::Pair(moved(first), moved(second)),
                Value::Box { label, content } => Value::Box {
                    label: label.clone(),
                    content: moved(content),
                },
                Value::Alternatives(first, second) => {
                    Value::Alternatives(moved(first), moved(second))
                }
                Value::Maybe(inside) => Value::Maybe(moved(inside)),
                Value::Closure(closure) => Value::Closure(Arc::new(closure.shifted(by))),
                Value::Cast { function, to } => Value::Cast {
                    function: moved(function),
                    to: moved(to),
                },
                Value::Arrow { from, to } => Value::Arrow {
                    from: moved(from),
                    to: moved(to),
                },
                Value::Some(of) => Value::Some(moved(of)),
            }
        })
    }
}

/// The pair of two values that are not both data. Nothing when a side is nothing, as
/// `a, ! = !`; the pair when both sides are certainly something; else the pair, or nothing
/// [22.11].
fn strict_pair(first: Value, second: Value) -> Result<Value, DataError> {
    if first.is_absent()? || second.is_absent()? {
        return Ok(Value::nothing());
    }
    let sure = first.is_present()? && second.is_present()?;
    let pair = Value::Pair(Arc::new(first), Arc::new(second));
    Ok(if sure { pair } else { pair.or_nothing() })
}

impl super::Closure {
    fn shifted(&self, by: crate::data::Level) -> super::Closure {
        super::Closure {
            parameter: self.parameter.clone(),
            domain: self.domain.shifted(by),
            body: Arc::new(self.body.shifted(by)),
            environment: self.environment.shifted(by),
        }
    }
}

impl super::Environment {
    fn shifted(&self, by: crate::data::Level) -> super::Environment {
        let mut values = Vec::new();
        let mut index = 0;
        while let Some(value) = self.lookup(index) {
            let name = crate::program::Written(Arc::from(self.name_of(index).unwrap_or("")));
            values.push((name, value.shifted(by)));
            index += 1;
        }
        values
            .into_iter()
            .rev()
            .fold(super::Environment::default(), |rest, (name, value)| {
                rest.with_named(&name, value)
            })
    }
}
