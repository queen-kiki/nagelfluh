//! `&`: what two pieces of data share. Alternatives meet pairwise, place by place; a run `T*`
//! on either side may take any number of the other's places. What two boxes share is what
//! their contents share, worked out at once when a content is plain and when looked at when
//! both are recursive. Nested data asks what the same two contents share many times over; one
//! `&` answers each such question once, so its work stays in step with the size of the data.

use std::{
    collections::{BTreeSet, HashMap},
    sync::Arc,
};

use super::{
    DataError,
    atoms::Atoms,
    hedge::{Data, Item, Later, MAX_ALTERNATIVES, Place, Sequence},
};
use crate::deep::deep;

impl Data {
    /// `a & b`: the tuples in both.
    pub fn meet(&self, other: &Data) -> Result<Data, DataError> {
        Meeting::default().data(self, other)
    }
}

impl Atoms {
    /// The atoms in both sets.
    pub fn meet(&self, other: &Atoms) -> Result<Atoms, DataError> {
        Meeting::default().atoms(self, other)
    }
}

/// One `&` under way: what pairs of plain contents were found to share. A content is the
/// piece it is: reading all of nested data to tell two pieces apart would take as long as
/// the work this saves. The pieces are kept, so that no other comes to stand where one stood.
#[derive(Default)]
struct Meeting {
    shared: HashMap<(*const Data, *const Data), Arc<Data>>,
    kept: Vec<Arc<Data>>,
}

impl Meeting {
    fn data(&mut self, mine: &Data, theirs: &Data) -> Result<Data, DataError> {
        if theirs.known_as_anything() || (!mine.is_plain() && mine == theirs) {
            return Ok(mine.clone());
        }
        if mine.known_as_anything() {
            return Ok(theirs.clone());
        }
        let (mine, theirs) = (mine.forced()?, theirs.forced()?);
        let mut shared = Vec::new();
        for first in &mine {
            for second in &theirs {
                shared.extend(deep(|| self.sequences(first, second))?);
                if shared.len() > MAX_ALTERNATIVES {
                    return Err(DataError::TooManyAlternatives {
                        limit: MAX_ALTERNATIVES,
                    });
                }
            }
        }
        Ok(Data::from_sequences(shared))
    }

    /// The alternatives that hold exactly the tuples of both sequences.
    fn sequences(&mut self, first: &[Place], second: &[Place]) -> Result<Vec<Sequence>, DataError> {
        match (first.split_first(), second.split_first()) {
            (None, None) => Ok(vec![Vec::new()]),
            (None, Some((Place::Many(_), rest))) => self.sequences(first, rest),
            (Some((Place::Many(_), rest)), None) => self.sequences(rest, second),
            (None, Some((Place::One(_), _))) | (Some((Place::One(_), _)), None) => Ok(Vec::new()),
            (Some((Place::One(mine), rest)), Some((Place::One(theirs), others))) => led_by(
                Place::One(self.atoms(mine, theirs)?),
                self.sequences(rest, others)?,
            ),
            (Some((Place::One(mine), rest)), Some((Place::Many(theirs), others))) => {
                let mut shared = led_by(
                    Place::One(self.atoms(mine, theirs)?),
                    self.sequences(rest, second)?,
                )?;
                shared.extend(self.sequences(first, others)?);
                Ok(shared)
            }
            (Some((Place::Many(mine), rest)), Some((Place::One(theirs), others))) => {
                let mut shared = led_by(
                    Place::One(self.atoms(mine, theirs)?),
                    self.sequences(first, others)?,
                )?;
                shared.extend(self.sequences(rest, second)?);
                Ok(shared)
            }
            (Some((Place::Many(mine), rest)), Some((Place::Many(theirs), others))) => {
                // `x* A & y* B` is `(x & y)*` and then `A & y* B` or `x* A & B`.
                let mut tails = self.sequences(rest, second)?;
                tails.extend(self.sequences(first, others)?);
                led_by(Place::Many(self.atoms(mine, theirs)?), tails)
            }
        }
    }

    fn atoms(&mut self, mine: &Atoms, theirs: &Atoms) -> Result<Atoms, DataError> {
        Ok(Atoms {
            leaves: mine.leaves.meet(&theirs.leaves),
            boxes: mine
                .boxes
                .combined(&theirs.boxes, |mine, theirs| self.content(mine, theirs))?,
        })
    }

    /// What two boxes may both hold.
    fn content(&mut self, mine: &Arc<Data>, theirs: &Arc<Data>) -> Result<Arc<Data>, DataError> {
        // The same piece, or two recursive types written alike. Plain data that is not the
        // same piece is not read to see whether it is written alike.
        let alike = Arc::ptr_eq(mine, theirs) || (!mine.is_plain() && mine == theirs);
        if alike || theirs.is_nothing() {
            return Ok(if theirs.is_nothing() {
                theirs.clone()
            } else {
                mine.clone()
            });
        }
        if mine.is_nothing() {
            return Ok(mine.clone());
        }
        // A plain side is finitely deep, so meeting it at once ends.
        if mine.is_plain() || theirs.is_plain() {
            let asked = (Arc::as_ptr(mine), Arc::as_ptr(theirs));
            if let Some(shared) = self.shared.get(&asked) {
                return Ok(shared.clone());
            }
            let shared = Arc::new(self.data(mine, theirs)?);
            self.shared.insert(asked, shared.clone());
            self.kept.extend([mine.clone(), theirs.clone()]);
            return Ok(shared);
        }
        // What several recursive types share is written one way, whatever the order they
        // met in: the questions about recursive types are then finitely many, and deciding
        // them ends.
        let mut parts = BTreeSet::new();
        shared_parts(mine, &mut parts);
        shared_parts(theirs, &mut parts);
        let mut parts = parts.into_iter().rev();
        let Some(mut shared) = parts.next() else {
            return Ok(mine.clone());
        };
        for part in parts {
            shared = Arc::new(Data::later(Later::Both(part, shared)));
        }
        Ok(shared)
    }
}

/// The data that `data` is what they share of, when it waits to be worked out as that; else
/// `data` itself.
fn shared_parts(data: &Arc<Data>, into: &mut BTreeSet<Arc<Data>>) {
    let mut alternatives = data.alternatives().iter();
    match (alternatives.next().map(Vec::as_slice), alternatives.next()) {
        (Some([Item::Later(Later::Both(first, second))]), None) => {
            shared_parts(first, into);
            shared_parts(second, into);
        }
        _ => {
            into.insert(data.clone());
        }
    }
}

/// Every tail with `place` in front; none when no atom can stand at a place for one.
fn led_by(place: Place, tails: Vec<Sequence>) -> Result<Vec<Sequence>, DataError> {
    let leads = match &place {
        Place::One(atoms) => !atoms.is_nothing(),
        Place::Many(_) => true,
    };
    if !leads {
        return Ok(Vec::new());
    }
    let run_of_nothing = matches!(&place, Place::Many(atoms) if atoms.is_nothing());
    let led = tails.into_iter().map(|tail| {
        if run_of_nothing {
            tail
        } else {
            std::iter::once(place.clone()).chain(tail).collect()
        }
    });
    Ok(led.collect())
}
