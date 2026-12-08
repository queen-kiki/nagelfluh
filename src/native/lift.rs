//! A native function as an operation of the core. It is given the bound of its result first,
//! the result type its `native def` declares, and then its arguments. Of arguments whose tuples
//! are few it applies the function to every combination and joins what it gives; of more, such
//! as types, it gives the bound. A pointwise function so lifted grows with its arguments
//! [21.2].
//!
//! The declaration is what a check goes by: of arguments too many to list, the function takes
//! all and gives something within the bound. Of arguments listed, it takes all when it gives
//! something for each combination, so a literal it gives nothing for is found in the check.
//! Checked, it fails where it does not keep its declaration: a result outside the bound, or a
//! combination its type takes that it gives nothing for or cannot read. Knows the core's data
//! and operations; nothing of the surface.

use std::sync::Arc;

use nagelfluh_core::{
    data::{Atom, Data, DataError, Tuple},
    program::Operation,
};

use super::function::{Called, Native};

/// The most combinations of arguments a native function is applied to one by one. Past it the
/// arguments are taken as their types, and the result is the bound.
pub const MAX_COMBINATIONS: usize = 256;

/// A native function as an operation. See the module comment.
#[derive(Debug)]
pub struct Lifted {
    name: String,
    function: Arc<dyn Native>,
    checked: bool,
}

impl Lifted {
    /// `function`, called `name` where it is written out; `checked`, it fails where it does
    /// not keep its declaration.
    pub fn new(name: String, function: Arc<dyn Native>, checked: bool) -> Lifted {
        Lifted {
            name,
            function,
            checked,
        }
    }

    /// The function does not keep its declaration, as `broken` says.
    fn broken(&self, broken: String) -> DataError {
        DataError::Broken {
            operation: self.name.clone(),
            broken,
        }
    }
}

impl Operation for Lifted {
    fn name(&self) -> &str {
        &self.name
    }

    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError> {
        let Some((bound, arguments)) = arguments.split_first() else {
            return Ok(Data::nothing());
        };
        let Some(combinations) = combinations(arguments)? else {
            return Ok(bound.clone());
        };
        let mut given = Data::nothing();
        for combination in &combinations {
            let tuples: Vec<&[_]> = combination.iter().map(Vec::as_slice).collect();
            match self.function.call(&tuples) {
                Called::Gave(data) => {
                    if self.checked && !data.within(bound)? {
                        return Err(self.broken(format!("gave {data}, outside its result type")));
                    }
                    given = given.sum(&data);
                }
                Called::Nothing if self.checked => {
                    let given = given_text(&tuples);
                    return Err(self.broken(format!("gave nothing for {given}")));
                }
                Called::Unread(position) if self.checked => {
                    let unread = Data::of_tuple(tuples[position]);
                    return Err(self.broken(format!("cannot read {unread}")));
                }
                Called::Nothing | Called::Unread(_) => {}
            }
        }
        Ok(given)
    }

    fn takes_all(&self, arguments: &[Data]) -> Result<bool, DataError> {
        let arguments = arguments.get(1..).unwrap_or_default();
        let Some(combinations) = combinations(arguments)? else {
            return Ok(true);
        };
        let gives = |combination: &Vec<Tuple>| {
            let tuples: Vec<&[_]> = combination.iter().map(Vec::as_slice).collect();
            matches!(self.function.call(&tuples), Called::Gave(_))
        };
        Ok(combinations.iter().all(gives))
    }
}

/// The tuples of one combination as written, side by side.
fn given_text(tuples: &[&[Atom]]) -> String {
    let written: Vec<String> = tuples
        .iter()
        .map(|t| Data::of_tuple(t).to_string())
        .collect();
    written.join(" ")
}

/// Every combination of one tuple of each argument, when there are at most `MAX_COMBINATIONS`.
fn combinations(arguments: &[Data]) -> Result<Option<Vec<Vec<Tuple>>>, DataError> {
    let mut combinations = vec![Vec::new()];
    for argument in arguments {
        let Some(tuples) = argument.tuples(MAX_COMBINATIONS)? else {
            return Ok(None);
        };
        if combinations.len().saturating_mul(tuples.len()) > MAX_COMBINATIONS {
            return Ok(None);
        }
        let longer = combinations.iter().flat_map(|combination| {
            let tuples = tuples.iter();
            tuples.map(move |tuple| combination.iter().chain([tuple]).cloned().collect())
        });
        combinations = longer.collect();
    }
    Ok(Some(combinations))
}
