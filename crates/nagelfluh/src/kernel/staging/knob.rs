//! A knob: a number the user turns while the program runs. It stands for one value of `Num`, as
//! an unknown does, and lifts to that type atom, so it never folds and a builtin on it gives a
//! computed unknown. It is its own atom, not an `Unknown`: its identity is where it is written,
//! not one handed out per run, and it carries its written value and the settings of its control
//! (a record, as written) for the host. `substitute` leaves it as it is. Knows unknowns' fitting;
//! no control, no host.

use std::{
    collections::BTreeSet,
    fmt::{self, Formatter},
    ops::Range,
};

use crate::kernel::{
    fitting::AtomPart,
    number::num_type,
    term::{Symbol, Term},
    unknown::part_of_one_value,
};

/// The symbol of a knob on `level`, written at `span` with `value`; `settings` is the record of
/// its control's settings as written, `()` for none. Two knobs are the same where they are
/// written at the same place with the same value.
#[derive(Clone, Debug)]
pub struct Knob {
    pub span: Range<usize>,
    pub value: f64,
    pub settings: Term,
    pub level: u32,
}

impl PartialEq for Knob {
    fn eq(&self, other: &Self) -> bool {
        self.span == other.span
            && self.value.to_bits() == other.value.to_bits()
            && self.level == other.level
    }
}

impl Symbol for Knob {
    type Children = ();

    /// `knob 0.3`.
    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "knob {:?}", self.value)
    }

    fn span(&self) -> Option<Range<usize>> {
        Some(self.span.clone())
    }

    /// `Num` one level up.
    fn lift(&self, _: &()) -> Option<Term> {
        Some(num_type(self.level + 1))
    }

    fn on_level(&self, _: &(), level: u32) -> bool {
        level == self.level
    }

    fn levels(&self, _: &(), into: &mut BTreeSet<u32>) {
        into.insert(self.level);
    }

    fn part_within(&self, _: &(), domain: &Term) -> AtomPart {
        let this = Term::new(self.clone(), ());
        part_of_one_value(&this, &num_type(self.level + 1), domain)
    }
}

/// The knob written at `span` with `value` and the record `settings`, on level 0.
pub fn knob(span: Range<usize>, value: f64, settings: Term) -> Term {
    Term::new(
        Knob {
            span,
            value,
            settings,
            level: 0,
        },
        (),
    )
}
