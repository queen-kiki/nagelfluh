//! A native function on whole sets: an `Operation` of the host, for what is more precise than a
//! pointwise function, such as a type given where one function lists no values. It is given the
//! bound of its result first, as a pointwise function is (`lift.rs`), then its arguments, and
//! must grow with them [21.2]. Checked, it fails where it gives something outside the bound.
//! Knows the core's operations; nothing of the surface.

use std::sync::Arc;

use nagelfluh_core::{
    data::{Data, DataError},
    program::Operation,
};

/// An operation of a native module under the name it is declared by. See the module comment.
#[derive(Debug)]
pub struct Whole {
    name: String,
    operation: Arc<dyn Operation>,
    checked: bool,
}

impl Whole {
    /// `operation`, called `name` where it is written out; `checked`, it fails where it gives
    /// something outside its bound.
    pub fn new(name: String, operation: Arc<dyn Operation>, checked: bool) -> Whole {
        Whole {
            name,
            operation,
            checked,
        }
    }
}

impl Operation for Whole {
    fn name(&self) -> &str {
        &self.name
    }

    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError> {
        let given = self.operation.apply(arguments)?;
        let Some(bound) = arguments.first() else {
            return Ok(given);
        };
        if self.checked && !given.within(bound)? {
            return Err(DataError::Broken {
                operation: self.name.clone(),
                broken: format!("gave {given}, outside its result type"),
            });
        }
        Ok(given)
    }

    fn takes_all(&self, arguments: &[Data]) -> Result<bool, DataError> {
        self.operation.takes_all(arguments)
    }
}
