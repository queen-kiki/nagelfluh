//! A builtin for the host's tests: a number times a factor, as a member of a native module.
//! Builds the crate's native modules; knows nothing of what a test checks about them.

use std::sync::Arc;

use nagelfluh::{
    kernel::{Primitive, PrimitiveError},
    native::Member,
};

/// Multiplies a number by its factor, one component at a time.
#[derive(Debug)]
pub struct Times {
    pub name: &'static str,
    pub factor: f64,
}

impl Primitive for Times {
    fn name(&self) -> &str {
        self.name
    }

    fn arity(&self) -> usize {
        1
    }

    fn componentwise(&self) -> bool {
        true
    }

    fn result_width(&self, widths: &[usize]) -> Option<usize> {
        (widths == [1]).then_some(1)
    }

    fn compute(&self, arguments: &[Vec<f64>]) -> Result<Vec<f64>, PrimitiveError> {
        Ok(arguments[0].iter().map(|x| self.factor * x).collect())
    }
}

/// The member `name` of a native module: the builtin multiplying by `factor`.
pub fn times(name: &'static str, factor: f64) -> (String, Member) {
    let primitive = Times { name, factor };
    (name.to_owned(), Member::Builtin(Arc::new(primitive)))
}
