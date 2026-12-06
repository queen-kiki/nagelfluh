//! Deciding: is this data within that, and does it hold anything. `within` is "this can show
//! it": `true` is certain, `false` means not shown. It is exact for finitely many tuples of
//! leaves against any data, which is every fit of a run. Between two types it shows what one
//! alternative of the wider covers, taking sets of atoms apart where that helps. Between
//! recursive types a question that comes back to itself is answered yes: the tuples are finite.

use super::{
    DataError,
    atoms::Atoms,
    hedge::{Data, Place, Sequence},
};
use crate::deep::deep;

/// How often an alternative is taken apart to be shown within several alternatives.
const MAX_SPLITS: usize = 4;

impl Data {
    /// Whether every tuple of `self` is in `other`, as far as this can show it.
    pub fn within(&self, other: &Data) -> Result<bool, DataError> {
        Deciding::default().within(self, other)
    }

    /// Whether both hold the same tuples, as far as this can show it.
    pub fn same(&self, other: &Data) -> Result<bool, DataError> {
        Ok(self.within(other)? && other.within(self)?)
    }

    /// Whether the data is `Any`, as far as this can show it. Every tuple of data is in `Any`,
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
struct Deciding {
    /// The pairs being shown: asked again, the answer is yes.
    assumed: Vec<(Data, Data)>,
    /// The data being searched for a tuple: asked again, there is none this way.
    searched: Vec<Data>,
}

impl Deciding {
    fn within(&mut self, narrow: &Data, wide: &Data) -> Result<bool, DataError> {
        if wide.known_as_anything() || narrow == wide {
            return Ok(true);
        }
        let wide = wide.forced()?;
        for alternative in narrow.forced()? {
            if !self.covered(&alternative, &wide, MAX_SPLITS)? {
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

    fn content_within(&mut self, narrow: &Data, wide: &Data) -> Result<bool, DataError> {
        if narrow.is_nothing() || wide.known_as_anything() || narrow == wide {
            return Ok(true);
        }
        // Plain data is finite in depth: the question gets smaller each time and is not asked
        // again.
        if narrow.is_plain() {
            return deep(|| self.within(narrow, wide));
        }
        if self
            .assumed
            .iter()
            .any(|(first, second)| first == narrow && second == wide)
        {
            return Ok(true);
        }
        self.assumed.push((narrow.clone(), wide.clone()));
        let within = deep(|| self.within(narrow, wide));
        self.assumed.pop();
        within
    }

    /// Whether the data holds a tuple.
    fn inhabited(&mut self, data: &Data) -> Result<bool, DataError> {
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
