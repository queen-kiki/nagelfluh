//! Findings: what a run or a check says about a program. A finding is a drop [25.1] to [25.14],
//! where a value met a type it does not fit and the part that did not fit was dropped, or a
//! value that is nothing or cannot be shown to be something; or a warning, where nothing is
//! dropped but what is written does nothing. The core only records them; saying them in words,
//! and which are errors, is for whoever shows them.

use crate::{program::Place, value::Value};

/// The kinds of finding.
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
pub enum FindingKind {
    /// An argument does not fit the domain of the function it is given to.
    ArgumentDropped,
    /// The result of a restricted function does not fit its result type.
    ResultDropped,
    /// A value does not have the type it is ascribed with `::` [25.4].
    DoesNotFit,
    /// Something with no function in it is applied: it gives itself.
    AppliesConstant,
    /// Something that is not data is given where only data can be.
    NotData,
    /// A box is opened or a label read in a tuple that has no such box.
    NoSuchBox,
    /// A position is read past the end of a tuple.
    PastTheEnd,
    /// A value is nothing, or cannot be shown to be something: `!` is failure.
    Nothing,
}

/// What did not fit, and the type it was fitted to.
#[derive(PartialEq, Clone, Debug)]
pub struct Misfit {
    pub value: Value,
    pub to: Value,
}

/// One finding.
#[derive(PartialEq, Clone, Debug)]
pub struct Finding {
    pub kind: FindingKind,
    /// The nearest place around where it arose.
    pub place: Option<Place>,
    pub misfit: Option<Misfit>,
}
