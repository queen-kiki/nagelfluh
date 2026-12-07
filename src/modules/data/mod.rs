//! Arrays: a buffer of bytes and a layout that says where its elements are (`layout.rs`). A
//! buffer is made only in Rust, by a module that reads one or by a host that gives one
//! (`buffer`); an array only by `view`, which checks that the layout fits the buffer; of an
//! element that is a boxed record, the record of the arrays of its fields (`records.rs`). Both are
//! sealed with the module's key (`sealed.rs`), whose `open` is a member; the bytes stay in the
//! store (`store.rs`) and never become data of the core. Members of the native module `data`:
//! `Buffer`, the type of buffers; `view`; `open`; `get` and `values` (`read.rs`); `size_add`,
//! `size_sub` and `size_mul`, exact arithmetic on sizes (`size.rs`). Its types and
//! the views made by layout arithmetic are `modules/data.nf`.

mod layout;
mod read;
mod records;
mod sealed;
mod size;
mod store;
mod view;

use std::sync::Arc;

use nagelfluh_core::{
    program::{Operation, Operator, Program, Written},
    run::run,
    value::Value,
};

use crate::native::{Member, NativeModule, key};

pub use read::MAX_VALUES;
pub use sealed::NAME;

/// The most buffers, layouts, arrays or indices an operation looks at one by one; of more,
/// such as a type, it gives what any of them can give.
const MAX_EXACT: usize = 64;

/// The names the parameters of a member's function are written with.
const PARAMETERS: [&str; 2] = ["a", "b"];

/// A buffer holding `bytes`, stored, as a value: what a module that reads one, or a host that
/// gives one, hands to a program.
pub fn buffer(bytes: Vec<u8>) -> Value {
    let size = bytes.len() as u64;
    let id = store::store(bytes);
    Value::known(sealed::buffer(&id, size))
}

/// The native module `data`, which `modules/data.nf` reads with `native use data;`.
pub fn data_module() -> NativeModule {
    let opened = key(NAME).got(&Some("open".into()));
    let open = opened.expect("a key is a record with open");
    let members = [
        ("Buffer", Value::known(sealed::buffers(1))),
        ("view", function(Arc::new(view::View), 2)),
        ("open", open),
        ("get", function(Arc::new(read::Get), 2)),
        ("values", function(Arc::new(read::Values), 1)),
        ("size_add", function(Arc::new(size::SizeOperation::Add), 2)),
        ("size_sub", function(Arc::new(size::SizeOperation::Sub), 2)),
        ("size_mul", function(Arc::new(size::SizeOperation::Mul), 2)),
    ];
    let members = members.into_iter();
    NativeModule {
        name: NAME.to_owned(),
        members: members
            .map(|(name, value)| (name.to_owned(), Member::Value(value)))
            .collect(),
    }
}

/// The function of `arity` parameters, each anything, around `operation`.
fn function(operation: Arc<dyn Operation>, arity: usize) -> Value {
    let anything = Arc::new(Program::Constant(crate::parse::ANY.clone()));
    let body = Program::Operate {
        operator: Operator(operation),
        level: 0,
        arguments: (0..arity).rev().map(Program::Variable).collect(),
    };
    let function = (0..arity)
        .rev()
        .fold(body, |body, parameter| Program::Lambda {
            parameter: Written(PARAMETERS[parameter].into()),
            domain: anything.clone(),
            body: Arc::new(body),
        });
    let made = run(&function, &[]).expect("a function of constants runs");
    made.value
}
