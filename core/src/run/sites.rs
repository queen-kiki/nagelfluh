//! The places, beside application and `&`, where a value can be dropped: opening a box,
//! reading a label or a position, and giving something that is not data where only data can
//! be. Each takes all of the tuples of a shape, and drops the others.

use super::{EvalError, Runner};
use crate::{
    data::{Data, DataError, Label},
    findings::FindingKind,
    value::Value,
};

impl Runner {
    /// The data in `value`, and whether it is known exactly. What is not data is dropped.
    pub(super) fn data_of(&mut self, value: &Value) -> (Data, bool) {
        if value.has_more_than_data() {
            self.found(FindingKind::NotData, None);
        }
        (value.data_part(), value.data_known())
    }

    /// What `value` holds when it is one box labelled `label`.
    pub(super) fn opened(&mut self, value: &Value, label: &Label) -> Result<Value, EvalError> {
        let one_box = Data::anything()?.boxed(label.clone());
        if drops(value, &one_box, &|has| has == label)? {
            self.found(FindingKind::NoSuchBox, None);
        }
        Ok(value.unboxed(label)?)
    }

    /// `value.label`
    pub(super) fn read(&mut self, value: &Value, label: &Label) -> Result<Value, EvalError> {
        if reading_drops(value, label)? {
            self.found(FindingKind::NoSuchBox, None);
        }
        Ok(value.got(label)?)
    }

    /// `value.index`
    pub(super) fn projected(&mut self, value: &Value, index: usize) -> Result<Value, EvalError> {
        if drops(value, &longer_than(index)?, &|_| false)? {
            self.found(FindingKind::PastTheEnd, None);
        }
        Ok(value.projected(index)?)
    }
}

/// Whether a part of `value` is something and not of the shape: its data is not within
/// `shape`, or a box of it has a label that `label_fits` does not take, or it holds a function.
fn drops(
    value: &Value,
    shape: &Data,
    label_fits: &dyn Fn(&Label) -> bool,
) -> Result<bool, DataError> {
    match value {
        Value::Data { data, .. } => Ok(!data.within(shape)?),
        Value::Alternatives(first, second) => {
            Ok(drops(first, shape, label_fits)? || drops(second, shape, label_fits)?)
        }
        Value::Maybe(inside) => drops(inside, shape, label_fits),
        Value::Box { label, .. } => Ok(!label_fits(label)),
        _ => Ok(true),
    }
}

/// Whether a tuple of `value` has no box labelled `label`.
fn reading_drops(value: &Value, label: &Label) -> Result<bool, DataError> {
    match value {
        Value::Data { data, .. } => Ok(!data.within(&has_label(label)?)?),
        Value::Alternatives(first, second) => {
            Ok(reading_drops(first, label)? || reading_drops(second, label)?)
        }
        Value::Maybe(inside) => reading_drops(inside, label),
        Value::Pair(first, second) => {
            Ok(reading_drops(first, label)? && reading_drops(second, label)?)
        }
        Value::Box { label: has, .. } => Ok(has != label),
        _ => Ok(true),
    }
}

/// The tuples that have a box labelled `label` somewhere.
fn has_label(label: &Label) -> Result<Data, DataError> {
    let any = Data::anything()?;
    any.tuple(&any.boxed(label.clone()))?.tuple(&any)
}

/// The tuples with more than `index` atoms.
fn longer_than(index: usize) -> Result<Data, DataError> {
    let atom = Data::atom()?;
    let mut tuples = Data::anything()?;
    for _ in 0..=index {
        tuples = atom.tuple(&tuples)?;
    }
    Ok(tuples)
}
