//! An operation of a host for the tests: an atom boxed under a label, as a member of a native
//! module. Knows nothing of what a test checks about it.

use std::sync::Arc;

use nagelfluh::native::Member;
use nagelfluh_core::{
    data::{Data, DataError},
    program::{Operation, Operator, Program, Written},
    run::run,
};

/// Boxes its argument under its label.
#[derive(Debug)]
pub struct Wrap {
    pub name: &'static str,
    pub label: &'static str,
}

impl Operation for Wrap {
    fn name(&self) -> &str {
        self.name
    }

    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError> {
        Ok(arguments[0].boxed(Some(self.label.into())))
    }
}

/// The member `name` of a native module: the function boxing an atom on level 0 under `label`.
pub fn wrap(name: &'static str, label: &'static str) -> (String, Member) {
    let function = Program::Lambda {
        parameter: Written("x".into()),
        domain: Arc::new(Program::Constant(
            Data::atom_on(0).expect("the atoms on a level are data"),
        )),
        body: Arc::new(Program::Operate {
            operator: Operator(Arc::new(Wrap { name, label })),
            level: 0,
            arguments: vec![Program::Variable(0)],
        }),
    };
    let made = run(&function, &[]).expect("a function of constants runs");
    (name.to_owned(), Member::Value(made.value))
}
