//! Reading the numbers of an array: `get array index`, the element at an index, and `values
//! array`, every element in order, the last dimension fastest, for an array of at most
//! `MAX_VALUES` elements. The bytes come from the store, through the array's layout. Of arrays
//! that are not few, such as a type, a number or numbers. Knows layouts, the store and the
//! module's sealed values.

use nagelfluh_core::{
    data::{Atom, Data, DataError, Kind, Leaf, Token},
    program::Operation,
};

use super::{MAX_EXACT, layout::Layout, sealed, store};

/// The most elements `values` gives as numbers of the core.
pub const MAX_VALUES: u64 = 4096;

#[derive(Debug)]
pub struct Get;

#[derive(Debug)]
pub struct Values;

impl Operation for Get {
    fn name(&self) -> &str {
        "get"
    }

    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError> {
        let (array, index) = (&arguments[0], &arguments[1]);
        let (Some(arrays), Some(indices)) = (array.tuples(MAX_EXACT)?, index.tuples(MAX_EXACT)?)
        else {
            return Ok(any_number());
        };
        let numbers = arrays.iter().flat_map(|array| {
            indices
                .iter()
                .filter_map(move |index| element(array, index))
        });
        Ok(numbers.fold(Data::nothing(), |all, number| all.sum(&number_data(number))))
    }

    fn takes_all(&self, arguments: &[Data]) -> Result<bool, DataError> {
        let (array, index) = (&arguments[0], &arguments[1]);
        let (Some(arrays), Some(indices)) = (array.tuples(MAX_EXACT)?, index.tuples(MAX_EXACT)?)
        else {
            return Ok(true);
        };
        let pairs = arrays
            .iter()
            .flat_map(|a| indices.iter().map(move |i| (a, i)));
        Ok(pairs
            .into_iter()
            .all(|(array, index)| element(array, index).is_some()))
    }
}

impl Operation for Values {
    fn name(&self) -> &str {
        "values"
    }

    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError> {
        let Some(arrays) = arguments[0].tuples(MAX_EXACT)? else {
            return any_number().many();
        };
        let mut all = Data::nothing();
        for numbers in arrays.iter().filter_map(|array| values(array)) {
            let tuple = numbers
                .into_iter()
                .try_fold(Data::unit(), |tuple, number| {
                    tuple.tuple(&number_data(number))
                })?;
            all = all.sum(&tuple);
        }
        Ok(all)
    }

    fn takes_all(&self, arguments: &[Data]) -> Result<bool, DataError> {
        let Some(arrays) = arguments[0].tuples(MAX_EXACT)? else {
            return Ok(true);
        };
        Ok(arrays.iter().all(|array| values(array).is_some()))
    }
}

/// The number at `index` of the array `array`, when both are what they say.
fn element(array: &[Atom], index: &[Atom]) -> Option<f64> {
    let ((id, _), layout) = sealed::read_array(array)?;
    let layout = Layout::read(layout)?;
    let index: Option<Vec<u64>> = index.iter().map(natural).collect();
    let bytes = store::bytes(id)?;
    let at = layout.position(&index?)?;
    layout.scalar().decode(bytes.get(at..)?)
}

/// Every number of the array `array`, when it has at most `MAX_VALUES`.
fn values(array: &[Atom]) -> Option<Vec<f64>> {
    let ((id, _), layout) = sealed::read_array(array)?;
    let layout = Layout::read(layout)?;
    if layout.count() > MAX_VALUES {
        return None;
    }
    let bytes = store::bytes(id)?;
    let read = |index: Vec<u64>| {
        layout
            .scalar()
            .decode(bytes.get(layout.position(&index)?..)?)
    };
    layout.indices().into_iter().map(read).collect()
}

/// A whole number not below 0, on any level.
fn natural(atom: &Atom) -> Option<u64> {
    super::layout::whole(std::slice::from_ref(atom)).and_then(|n| u64::try_from(n).ok())
}

fn number_data(number: f64) -> Data {
    Data::leaf(&Leaf::new(Token::number(number), 0))
}

fn any_number() -> Data {
    Data::kinds(&[Kind::Whole, Kind::Fraction], 0)
}
