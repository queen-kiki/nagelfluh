//! A hole: `_`, an input not connected yet. It fits any domain, all of it, and records the
//! domain as what is expected of it, a note at its own place; a builtin on it gives a number not
//! known yet, as on an unknown, and `Num` when checking. It is on level `up` and lifts to a hole
//! one level further up; the domain it meets is taken down to a type of values on level 0, the
//! type expected of what is plugged in. Knows places and findings; no program is lowered with one.

use std::{
    collections::BTreeSet,
    fmt::{self, Formatter},
};

use crate::kernel::{
    findings::{FindingKind, record_at},
    fitting::AtomPart,
    level::levels,
    lift::lower_normal_form,
    program::Place,
    term::{Symbol, Term},
};

/// The symbol of the hole written at `place`, lifted `up` times.
#[derive(PartialEq, Clone, Debug)]
pub struct Hole {
    pub place: Place,
    pub up: u32,
}

impl Symbol for Hole {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("_")
    }

    fn lift(&self, _: &()) -> Option<Term> {
        Some(Term::new(
            Hole {
                place: self.place,
                up: self.up + 1,
            },
            (),
        ))
    }

    fn on_level(&self, _: &(), level: u32) -> bool {
        level == self.up
    }

    fn levels(&self, _: &(), into: &mut BTreeSet<u32>) {
        into.insert(self.up);
    }

    /// All of it, whatever the domain.
    fn part_within(&self, _: &(), domain: &Term) -> AtomPart {
        self.expects(domain);
        AtomPart::Parts(vec![Term::new(self.clone(), ())])
    }
}

impl Hole {
    /// Records `domain`, taken down to a type of values on level 0 where it can be, as expected
    /// here.
    pub(in crate::kernel) fn expects(&self, domain: &Term) {
        let mut expected = domain.clone();
        while levels(&expected).first().is_some_and(|&lowest| lowest > 1)
            && let Some(lower) = lower_normal_form(&expected)
        {
            expected = lower;
        }
        record_at(self.place, FindingKind::HoleExpects { expected });
    }
}

/// The hole written at `place`.
pub fn hole(place: Place) -> Term {
    Term::new(Hole { place, up: 0 }, ())
}
