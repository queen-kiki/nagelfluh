//! Counting with `fold` [19]: a number is a chain of boxes, `z: ()` under `n` boxes labelled
//! `s`, which a `fold` walks once per `s`; `NatTree` is the type of every such chain. Knows the
//! core's data; nothing of the surface.

use std::sync::LazyLock;

use nagelfluh_core::data::Data;

/// The name of the type of every chain.
pub const NAT_TREE: &str = "NatTree";

/// The labels of a chain's boxes [19.1].
const ZERO: &str = "z";
const NEXT: &str = "s";

/// `μ T. z: () | s: T`: every chain. Labels have no level, so it is its own lift.
pub fn nat_tree() -> Data {
    NAT_TREE_DATA.clone()
}

static NAT_TREE_DATA: LazyLock<Data> = LazyLock::new(|| {
    let (variable, itself) = Data::variable();
    let zero = Data::unit().boxed(Some(ZERO.into()));
    let description = zero.sum(&itself.boxed(Some(NEXT.into())));
    Data::recursive(variable, &description).expect("a chain names itself inside a box")
});
