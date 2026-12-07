//! Deciding: is this data within that, and does it hold anything. Both are exact [18.3].
//! `within` first looks for what one alternative of the wider data covers, taking sets of
//! atoms apart where that helps; that shows most of what is true at once. What it does not
//! show is decided in `include.rs`. Between recursive types a question that comes back to
//! itself is answered yes: the tuples are finite. Over 300 lines: the two questions and the
//! memory of what was asked, which they share.

use std::{collections::HashMap, sync::Arc};

use super::{
    DataError,
    atoms::Atoms,
    hedge::{Data, Place, Sequence},
    include::MAX_STATES,
};
use crate::deep::deep;

/// How often an alternative is taken apart to be shown within several alternatives.
const MAX_SPLITS: usize = 4;

impl Data {
    /// Whether every tuple of `self` is in `other`. Exact [18.3].
    pub fn within(&self, other: &Data) -> Result<bool, DataError> {
        Deciding::default().within(self, other)
    }

    /// Whether both hold the same tuples. Exact.
    pub fn same(&self, other: &Data) -> Result<bool, DataError> {
        Ok(self.within(other)? && other.within(self)?)
    }

    /// Whether the data is `Any`. Every tuple of data is in `Any`,
    /// so this asks whether `Any` is within the data; data that is finite in depth is not.
    pub fn is_anything(&self) -> Result<bool, DataError> {
        if self.known_as_anything() || self.is_plain() {
            return Ok(self.known_as_anything());
        }
        Data::anything()?.within(self)
    }

    /// The same tuples written shorter: without the alternatives that another alternative
    /// holds whole, here and in every box. Data that is not finite in depth is as it is.
    pub fn simplified(&self) -> Result<Data, DataError> {
        if !self.is_plain() {
            return Ok(self.clone());
        }
        deep(|| {
            let inside = |place: Place| match place {
                Place::One(atoms) => Place::One(atoms.with_contents(shorter)),
                Place::Many(atoms) => Place::Many(atoms.with_contents(shorter)),
            };
            let simplify = |sequence: Sequence| sequence.into_iter().map(inside).collect();
            let sequences: Vec<Sequence> = self.forced()?.into_iter().map(simplify).collect();
            let mut kept: Vec<Sequence> = Vec::new();
            for (at, sequence) in sequences.iter().enumerate() {
                let mut held_by_another = false;
                for (other_at, other) in sequences.iter().enumerate() {
                    // Of two alternatives that hold each other the first is kept.
                    let held = other_at != at
                        && Deciding::default().covers(other, sequence)?
                        && (other_at < at || !Deciding::default().covers(sequence, other)?);
                    held_by_another |= held;
                }
                if !held_by_another {
                    kept.push(sequence.clone());
                }
            }
            Ok(Data::from_sequences(kept))
        })
    }

    /// Whether the data holds no tuple. Exact.
    pub fn holds_nothing(&self) -> Result<bool, DataError> {
        Ok(!Deciding::default().inhabited(self)?)
    }
}

/// `data` simplified; as it is when that stops.
fn shorter(data: &Data) -> Data {
    data.simplified().unwrap_or_else(|_| data.clone())
}

/// One question and the questions it came from.
#[derive(Default)]
pub(super) struct Deciding {
    /// The pairs being shown, and those shown since: asked again, the answer is yes.
    assumed: Vec<(Arc<Data>, Arc<Data>)>,
    /// The data being searched for a tuple: asked again, there is none this way.
    searched: Vec<Data>,
    /// The answers so far that rest on no pair being assumed: every answer about plain data,
    /// and every "no". Nested data asks the same question about what its boxes hold many
    /// times over; answered once, the work stays in step with the size.
    answered: HashMap<(Asked, Asked), bool>,
    /// The pieces the answers are about, kept so that no other piece comes to stand where
    /// one of them stood.
    pub(super) kept: Vec<Arc<Data>>,
    /// The ways a tuple of plain content can be among several pieces of data
    /// (`include.rs`), by what was asked.
    pub(super) ways: HashMap<(Asked, Vec<Asked>), Vec<Vec<bool>>>,
    /// The states walked through so far.
    walked: usize,
}

/// What a question is about. Plain data is the piece it is: nested data shares what its
/// boxes hold, and reading all of it to tell two pieces apart would take as long as the
/// work it saves. Data that waits to be worked out is how it is written, since working it
/// out makes it anew each time.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum Asked {
    Piece(*const Data),
    Written(Arc<Data>),
}

impl Asked {
    pub(super) fn about(data: &Arc<Data>) -> Asked {
        if data.is_plain() {
            Asked::Piece(Arc::as_ptr(data))
        } else {
            Asked::Written(data.clone())
        }
    }
}

impl Deciding {
    /// One more state walked through; an error past the most one `within` may walk.
    pub(super) fn step(&mut self) -> Result<(), DataError> {
        self.walked += 1;
        if self.walked > MAX_STATES {
            return Err(DataError::TooManyStates { limit: MAX_STATES });
        }
        Ok(())
    }

    fn within(&mut self, narrow: &Data, wide: &Data) -> Result<bool, DataError> {
        // Plain data is not read to see whether the two are written alike: nested, that takes
        // as long as deciding.
        if wide.known_as_anything() || (!narrow.is_plain() && narrow == wide) {
            return Ok(true);
        }
        self.step()?;
        let wide = wide.forced()?;
        for alternative in narrow.forced()? {
            if !self.covered(&alternative, &wide, MAX_SPLITS)?
                && !self.included(&alternative, &wide)?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether the alternatives of `wide` hold every tuple of `alternative`.
    fn covered(
        &mut self,
        alternative: &[Place],
        wide: &[Sequence],
        splits: usize,
    ) -> Result<bool, DataError> {
        for candidate in wide {
            if self.covers(candidate, alternative)? {
                return Ok(true);
            }
        }
        let Some(parts) = taken_apart(alternative).filter(|_| splits > 0) else {
            return Ok(false);
        };
        for part in parts {
            if !self.covered(&part, wide, splits - 1)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether the sequence `wide` holds every tuple of the sequence `narrow`.
    fn covers(&mut self, wide: &[Place], narrow: &[Place]) -> Result<bool, DataError> {
        match (narrow.split_first(), wide.split_first()) {
            (None, None) => Ok(true),
            (None, Some((Place::Many(_), rest))) => self.covers(rest, narrow),
            (None, Some((Place::One(_), _))) | (Some(_), None) => Ok(false),
            (Some((Place::One(atoms), rest)), Some((Place::One(takes), others))) => {
                Ok(self.atoms_within(atoms, takes)? && self.covers(others, rest)?)
            }
            (Some((Place::Many(_), _)), Some((Place::One(_), _))) => Ok(false),
            (
                Some((Place::One(atoms) | Place::Many(atoms), rest)),
                Some((Place::Many(takes), others)),
            ) => Ok(
                (self.atoms_within(atoms, takes)? && self.covers(wide, rest)?)
                    || self.covers(others, narrow)?,
            ),
        }
    }

    fn atoms_within(&mut self, narrow: &Atoms, wide: &Atoms) -> Result<bool, DataError> {
        if !narrow.leaves.within(&wide.leaves) {
            return Ok(false);
        }
        for label in narrow.boxes.labels().chain(wide.boxes.labels()) {
            if !self.content_within(narrow.boxes.content(label), wide.boxes.content(label))? {
                return Ok(false);
            }
        }
        self.content_within(narrow.boxes.others(), wide.boxes.others())
    }

    pub(super) fn content_within(
        &mut self,
        narrow: &Arc<Data>,
        wide: &Arc<Data>,
    ) -> Result<bool, DataError> {
        if narrow.is_nothing() || wide.known_as_anything() || Arc::ptr_eq(narrow, wide) {
            return Ok(true);
        }
        let asked = (Asked::about(narrow), Asked::about(wide));
        // Plain data is finite in depth: the question gets smaller each time, and its answer
        // rests on no pair being shown.
        if narrow.is_plain() {
            if let Some(answer) = self.answered.get(&asked) {
                return Ok(*answer);
            }
            let answer = deep(|| self.within(narrow, wide))?;
            self.keep(asked, answer, narrow, wide);
            return Ok(answer);
        }
        if self
            .assumed
            .iter()
            .any(|(first, second)| first == narrow && second == wide)
        {
            return Ok(true);
        }
        if self.answered.contains_key(&asked) {
            return Ok(false);
        }
        // A pair that was shown stays assumed: what showed it rests only on pairs assumed
        // before it, and those go only together with it. A pair that was not shown takes
        // with it all that was assumed while it was tried, and is not within whatever is
        // assumed, so that answer is kept.
        let before = self.assumed.len();
        self.assumed.push((narrow.clone(), wide.clone()));
        let within = deep(|| self.within(narrow, wide))?;
        if !within {
            self.assumed.truncate(before);
            self.keep(asked, false, narrow, wide);
        }
        Ok(within)
    }

    fn keep(&mut self, asked: (Asked, Asked), answer: bool, narrow: &Arc<Data>, wide: &Arc<Data>) {
        self.answered.insert(asked, answer);
        self.kept.extend([narrow.clone(), wide.clone()]);
    }

    /// Whether the data holds a tuple.
    pub(super) fn inhabited(&mut self, data: &Data) -> Result<bool, DataError> {
        if data.is_plain() {
            return Ok(data.plain_and_inhabited());
        }
        if self.searched.contains(data) {
            return Ok(false);
        }
        self.searched.push(data.clone());
        let found = deep(|| self.some_alternative_inhabited(data));
        self.searched.pop();
        found
    }

    fn some_alternative_inhabited(&mut self, data: &Data) -> Result<bool, DataError> {
        'alternatives: for alternative in data.forced()? {
            for place in &alternative {
                if let Place::One(atoms) = place
                    && !self.some_atom(atoms)?
                {
                    continue 'alternatives;
                }
            }
            return Ok(true);
        }
        Ok(false)
    }

    fn some_atom(&mut self, atoms: &Atoms) -> Result<bool, DataError> {
        if !atoms.leaves.is_nothing() {
            return Ok(true);
        }
        for content in atoms.boxes.contents() {
            if self.inhabited(content)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// The alternative as several that together hold the same tuples: its first place for one
/// atom that has parts, taken apart.
fn taken_apart(alternative: &[Place]) -> Option<Vec<Sequence>> {
    alternative.iter().enumerate().find_map(|(at, place)| {
        let Place::One(atoms) = place else {
            return None;
        };
        let parts = atoms.parts();
        (parts.len() > 1).then(|| {
            let with_part = |part| {
                let mut sequence = alternative.to_vec();
                sequence[at] = Place::One(part);
                sequence
            };
            parts.into_iter().map(with_part).collect()
        })
    })
}
