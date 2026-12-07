//! Boxed record elements: an element `{u: f64, v: f64}` is its fields side by side, packed, in
//! the order written, so a layout of such elements is the record of the layouts of its fields,
//! each with the same shape and strides and its offset moved by the sizes before it. That is
//! how `view` makes a record of arrays of one. Offsets that are not known, as in a type, are any
//! whole number. Knows the core's data and records; nothing of the store.

use nagelfluh_core::{
    data::{Atom, Data, DataError, Kind, Leaf, Level, Token},
    deep,
    value::Value,
};

use super::MAX_EXACT;
use crate::parse::record;

/// The layouts of the fields of `layout`'s element, by label, when the element is a boxed
/// record.
pub fn fields(layout: &Data) -> Result<Option<Vec<(String, Data)>>, DataError> {
    let element = layout.got(&Some("element".into()))?;
    let inside = element.unboxed(&None)?;
    if inside.is_nothing() {
        return Ok(None);
    }
    let Some(fields) = record::fields(&Value::known(inside)) else {
        return Ok(None);
    };
    let base = number(&layout.got(&Some("offset".into()))?)?;
    let mut before = Some(0_u64);
    let mut layouts = Vec::new();
    for (label, element) in fields {
        let element = element.data_part();
        let offset = match (base, before) {
            (Some((base, level)), Some(before)) => leaf(base + before as f64, level),
            _ => Data::kinds(&[Kind::Whole], 0),
        };
        layouts.push((label, field_layout(layout, &element, &offset)?));
        before = before
            .zip(size(&element)?)
            .map(|(before, size)| before + size);
    }
    Ok(Some(layouts))
}

/// `layout` with `element` and `offset` in place of its own.
fn field_layout(layout: &Data, element: &Data, offset: &Data) -> Result<Data, DataError> {
    let kept = |label: &str| -> Result<Data, DataError> {
        let label = Some(label.into());
        Ok(layout.got(&label)?.boxed(label))
    };
    element
        .boxed(Some("element".into()))
        .tuple(&kept("shape")?)?
        .tuple(&kept("strides")?)?
        .tuple(&offset.boxed(Some("offset".into())))
}

/// The bytes of one `element`, when they are known: a scalar's bits over 8, a boxed record's
/// fields together.
fn size(element: &Data) -> Result<Option<u64>, DataError> {
    let inside = element.unboxed(&None)?;
    if !inside.is_nothing() {
        let Some(fields) = record::fields(&Value::known(inside)) else {
            return Ok(None);
        };
        let mut total = 0;
        for (_, element) in fields {
            let Some(size) = deep(|| size(&element.data_part()))? else {
                return Ok(None);
            };
            total += size;
        }
        return Ok(Some(total));
    }
    let bits = number(&element.got(&Some("bits".into()))?)?;
    Ok(bits.map(|(bits, _)| bits as u64 / 8))
}

/// The one whole number `data` is, and its level.
fn number(data: &Data) -> Result<Option<(f64, Level)>, DataError> {
    let Some(tuples) = data.tuples(MAX_EXACT)? else {
        return Ok(None);
    };
    Ok(match tuples.as_slice() {
        [tuple] => match tuple.as_slice() {
            [Atom::Leaf(leaf)] => match leaf.token {
                Token::Number(bits) => Some((f64::from_bits(bits), leaf.level)),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    })
}

fn leaf(number: f64, level: Level) -> Data {
    Data::leaf(&Leaf::new(Token::number(number), level))
}
