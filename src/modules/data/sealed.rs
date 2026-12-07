//! The module's values as data of the core: a buffer, `‹data›: (buffer: (id: "…", bytes: n))`,
//! and an array, `‹data›: (array: (buffer: <a buffer>, layout: …))`, both in a box under the
//! module's seal, so that nothing but this module makes one. An array holds its buffer sealed,
//! so that a view of it can be made of the same buffer. Reading them back out of a tuple.
//! Knows the core's data and the seal; nothing of the store.

use nagelfluh_core::data::{Atom, Data, DataError, Kind, LabelName, Leaf, Token};

use super::layout::{field, whole};
use crate::parse::key;

/// The name of the native module, which names its seal.
pub const NAME: &str = "data";

fn seal() -> LabelName {
    LabelName::Sealed(key::native(NAME))
}

fn labelled(data: &Data, label: &str) -> Data {
    data.boxed(Some(label.into()))
}

/// The buffer of `bytes` bytes stored under `id`.
pub fn buffer(id: &str, bytes: u64) -> Data {
    let id = labelled(&Data::leaf(&Leaf::new(Token::text(id), 0)), "id");
    let size = labelled(
        &Data::leaf(&Leaf::new(Token::number(bytes as f64), 0)),
        "bytes",
    );
    let record = id.tuple(&size).expect("two boxes are one tuple");
    labelled(&record, "buffer").boxed(Some(seal()))
}

/// Every buffer, on `level`: the type of buffers.
pub fn buffers(level: i64) -> Data {
    let id = labelled(&Data::kinds(&[Kind::Text], level), "id");
    let size = labelled(&Data::kinds(&[Kind::Whole], level), "bytes");
    let record = id.tuple(&size).expect("two boxes are one tuple");
    labelled(&record, "buffer").boxed(Some(seal()))
}

/// The array of the buffers `buffer` with the layouts of `layout`.
pub fn array(buffer: &Data, layout: &Data) -> Result<Data, DataError> {
    let record = labelled(buffer, "buffer").tuple(&labelled(layout, "layout"))?;
    Ok(labelled(&record, "array").boxed(Some(seal())))
}

/// What the module's box `tuple` holds under `kind`, when it is one.
fn opened<'t>(tuple: &'t [Atom], kind: &str) -> Option<&'t [Atom]> {
    match tuple {
        [Atom::Box(Some(label), content)] if *label == seal() => field(content, kind),
        _ => None,
    }
}

/// The id and size of the buffer `tuple`, when it is one.
pub fn read_buffer(tuple: &[Atom]) -> Option<(&str, u64)> {
    let record = opened(tuple, "buffer")?;
    let id = match field(record, "id")? {
        [Atom::Leaf(leaf)] => match &leaf.token {
            Token::Text(text) => text,
            _ => return None,
        },
        _ => return None,
    };
    let bytes = u64::try_from(whole(field(record, "bytes")?)?).ok()?;
    Some((id, bytes))
}

/// The buffer's id and size and the layout of the array `tuple`, when it is one.
pub fn read_array(tuple: &[Atom]) -> Option<((&str, u64), &[Atom])> {
    let record = opened(tuple, "array")?;
    let buffer = read_buffer(field(record, "buffer")?)?;
    Some((buffer, field(record, "layout")?))
}
