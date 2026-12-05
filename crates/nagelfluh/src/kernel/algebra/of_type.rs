//! `e :: T`, the typing of SPEC section 5: `lift e` within `T` [5.1]. Knows no kind of atom.

use crate::kernel::{
    alternatives::{AlgebraError, within},
    lift::lift,
    term::Term,
};

/// `e :: t`.
pub fn of_type(e: &Term, t: &Term) -> Result<bool, AlgebraError> {
    Ok(within(&lift(e)?, t))
}
