//! `&`: what two pieces of data share. Alternatives meet pairwise, place by place; a run `T*`
//! on either side may take any number of the other's places. What two boxes share is what
//! their contents share, worked out at once when a content is plain and when looked at when
//! both are recursive.

use std::sync::Arc;

use super::{
    DataError,
    atoms::Atoms,
    hedge::{Data, Later, MAX_ALTERNATIVES, Place, Sequence},
};
use crate::deep::deep;

impl Data {
    /// `a & b`: the tuples in both.
    pub fn meet(&self, other: &Data) -> Result<Data, DataError> {
        if other.known_as_anything() || self == other {
            return Ok(self.clone());
        }
        if self.known_as_anything() {
            return Ok(other.clone());
        }
        let (mine, theirs) = (self.forced()?, other.forced()?);
        let mut shared = Vec::new();
        for first in &mine {
            for second in &theirs {
                shared.extend(deep(|| meet_sequences(first, second))?);
                if shared.len() > MAX_ALTERNATIVES {
                    return Err(DataError::TooManyAlternatives {
                        limit: MAX_ALTERNATIVES,
                    });
                }
            }
        }
        Ok(Data::from_sequences(shared))
    }
}

/// The alternatives that hold exactly the tuples of both sequences.
fn meet_sequences(first: &[Place], second: &[Place]) -> Result<Vec<Sequence>, DataError> {
    match (first.split_first(), second.split_first()) {
        (None, None) => Ok(vec![Vec::new()]),
        (None, Some((Place::Many(_), rest))) => meet_sequences(first, rest),
        (Some((Place::Many(_), rest)), None) => meet_sequences(rest, second),
        (None, Some((Place::One(_), _))) | (Some((Place::One(_), _)), None) => Ok(Vec::new()),
        (Some((Place::One(mine), rest)), Some((Place::One(theirs), others))) => led_by(
            Place::One(mine.meet(theirs)?),
            meet_sequences(rest, others)?,
        ),
        (Some((Place::One(mine), rest)), Some((Place::Many(theirs), others))) => {
            let mut shared = led_by(
                Place::One(mine.meet(theirs)?),
                meet_sequences(rest, second)?,
            )?;
            shared.extend(meet_sequences(first, others)?);
            Ok(shared)
        }
        (Some((Place::Many(mine), rest)), Some((Place::One(theirs), others))) => {
            let mut shared = led_by(
                Place::One(mine.meet(theirs)?),
                meet_sequences(first, others)?,
            )?;
            shared.extend(meet_sequences(rest, second)?);
            Ok(shared)
        }
        (Some((Place::Many(mine), rest)), Some((Place::Many(theirs), others))) => {
            // `x* A & y* B` is `(x & y)*` and then `A & y* B` or `x* A & B`.
            let mut tails = meet_sequences(rest, second)?;
            tails.extend(meet_sequences(first, others)?);
            led_by(Place::Many(mine.meet(theirs)?), tails)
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

impl Atoms {
    /// The atoms in both sets.
    pub fn meet(&self, other: &Atoms) -> Result<Atoms, DataError> {
        Ok(Atoms {
            leaves: self.leaves.meet(&other.leaves),
            boxes: self.boxes.combined(&other.boxes, shared_content)?,
        })
    }
}

/// What two boxes may both hold.
fn shared_content(mine: &Arc<Data>, theirs: &Arc<Data>) -> Result<Arc<Data>, DataError> {
    if mine == theirs || theirs.is_nothing() {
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
        return Ok(Arc::new(mine.meet(theirs)?));
    }
    Ok(Arc::new(Data::later(Later::Both(
        mine.clone(),
        theirs.clone(),
    ))))
}
