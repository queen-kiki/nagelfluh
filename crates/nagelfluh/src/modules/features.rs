//! Features of a track: functions of time the host supplies (`rms`, `mel_2`). Each is a
//! primitive the kernel never computes (`Primitive::supplied`): applied to a time, known or not,
//! it gives a computed unknown that remembers the feature and the time, and lowering reads it
//! through the host's callback per frame. Which features exist is the caller's list.

use std::sync::Arc;

use crate::kernel::{Primitive, PrimitiveError, Term, builtin};

/// The feature named `name`: one number at one time in seconds.
#[derive(Debug)]
pub struct Feature {
    pub name: String,
}

impl Primitive for Feature {
    fn name(&self) -> &str {
        &self.name
    }

    fn arity(&self) -> usize {
        1
    }

    fn componentwise(&self) -> bool {
        false
    }

    fn result_width(&self, widths: &[usize]) -> Option<usize> {
        (widths == [1]).then_some(1)
    }

    fn compute(&self, _: &[Vec<f64>]) -> Result<Vec<f64>, PrimitiveError> {
        Err(PrimitiveError {
            name: self.name.clone(),
            message: "supplied by the host".into(),
        })
    }

    fn supplied(&self) -> bool {
        true
    }
}

/// The features named `names`, as values of the environment.
pub fn features(names: &[String]) -> Vec<(String, Term)> {
    names
        .iter()
        .map(|name| {
            let feature = Feature { name: name.clone() };
            (name.clone(), builtin(Arc::new(feature)))
        })
        .collect()
}
