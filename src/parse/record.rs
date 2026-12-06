//! Records as the surface reads them out of a value: a tuple of labelled boxes, its fields in
//! order. A module's value is one, and so is the type of a `given` written `(a: A, b: B)`.
//! Knows the core's values; nothing of syntax.

use nagelfluh_core::{data::Data, value::Value};

/// The labels of a record and what each holds, in order; `None` for a value that is not one
/// tuple of labelled boxes, and for `()`.
pub fn fields(value: &Value) -> Option<Vec<(String, Value)>> {
    Some(parts(value)?).filter(|fields| !fields.is_empty())
}

/// The labels of the record `value`, in order; none when it is not a record.
pub fn labels(value: &Value) -> Vec<String> {
    let fields = fields(value).unwrap_or_default();
    fields.into_iter().map(|(label, _)| label).collect()
}

/// The record of `members` in order.
pub fn record(members: &[(String, Value)]) -> Result<Value, nagelfluh_core::data::DataError> {
    let mut record = Value::known(Data::unit());
    for (name, value) in members {
        let field = value.clone().boxed(Some(name.as_str().into()));
        record = record.tuple(field)?;
    }
    Ok(record)
}

fn parts(value: &Value) -> Option<Vec<(String, Value)>> {
    match value {
        Value::Data { data, known } => {
            let known = |content| Value::Data {
                data: content,
                known: *known,
            };
            let fields = data_fields(data)?.into_iter();
            Some(
                fields
                    .map(|(label, content)| (label, known(content)))
                    .collect(),
            )
        }
        Value::Pair(first, second) => {
            let mut fields = parts(first)?;
            fields.extend(parts(second)?);
            Some(fields)
        }
        Value::Box {
            label: Some(label),
            content,
        } => Some(vec![(label.to_string(), content.as_ref().clone())]),
        _ => None,
    }
}

/// The fields of data that is one tuple of labelled boxes; none for `()`.
fn data_fields(data: &Data) -> Option<Vec<(String, Data)>> {
    let alternatives = data.places().ok()?;
    let [places] = alternatives.as_slice() else {
        return None;
    };
    let field = |(atoms, many): &(nagelfluh_core::data::Atoms, bool)| {
        let (leaves, boxes) = atoms.leaves_and_boxes();
        match boxes.as_slice() {
            [(Some(Some(label)), content)] if !*many && leaves.is_nothing() => {
                Some((label.to_string(), content.clone()))
            }
            _ => None,
        }
    };
    places.iter().map(field).collect()
}
