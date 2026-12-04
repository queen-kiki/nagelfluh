//! A module: a named bundle of declarations, and the modules whose members its definitions
//! use.

use crate::declaration::Declaration;

/// A named bundle of declarations. A definition's source may name the members declared before
/// it and those of the modules in `requires`, unqualified.
#[derive(Clone)]
pub struct Module {
    pub name: String,
    pub requires: Vec<String>,
    pub declarations: Vec<Declaration>,
}
