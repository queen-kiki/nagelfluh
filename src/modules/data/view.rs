//! `view buffer layout`: the array of a buffer seen through a layout, when the layout fits the
//! buffer; the only way an array is made. Of buffers and layouts that are few it checks each
//! pair and drops those that do not fit. Of more, such as types, it gives the array of all of
//! them, unchecked: so `view Buffer L` is the type of the arrays of layout `L`. Knows layouts
//! and the module's sealed values.

use nagelfluh_core::{
    data::{Data, DataError},
    program::Operation,
};

use super::{MAX_EXACT, layout::Layout, sealed};

#[derive(Debug)]
pub struct View;

impl Operation for View {
    fn name(&self) -> &str {
        "view"
    }

    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError> {
        let (buffer, layout) = (&arguments[0], &arguments[1]);
        let (Some(buffers), Some(layouts)) = (buffer.tuples(MAX_EXACT)?, layout.tuples(MAX_EXACT)?)
        else {
            return sealed::array(buffer, layout);
        };
        let mut arrays = Data::nothing();
        for buffer in &buffers {
            for layout in &layouts {
                if fits(buffer, layout) {
                    let buffer = Data::of_tuple(buffer);
                    arrays = arrays.sum(&sealed::array(&buffer, &Data::of_tuple(layout))?);
                }
            }
        }
        Ok(arrays)
    }

    fn takes_all(&self, arguments: &[Data]) -> Result<bool, DataError> {
        let (buffer, layout) = (&arguments[0], &arguments[1]);
        let (Some(buffers), Some(layouts)) = (buffer.tuples(MAX_EXACT)?, layout.tuples(MAX_EXACT)?)
        else {
            return Ok(true);
        };
        let pairs = buffers
            .iter()
            .flat_map(|b| layouts.iter().map(move |l| (b, l)));
        Ok(pairs
            .into_iter()
            .all(|(buffer, layout)| fits(buffer, layout)))
    }
}

/// Whether `layout` is a layout that fits the buffer `buffer`.
fn fits(buffer: &[nagelfluh_core::data::Atom], layout: &[nagelfluh_core::data::Atom]) -> bool {
    let size = sealed::read_buffer(buffer).map(|(_, bytes)| bytes);
    let layout = Layout::read(layout);
    size.zip(layout)
        .is_some_and(|(bytes, layout)| layout.fits(bytes))
}
