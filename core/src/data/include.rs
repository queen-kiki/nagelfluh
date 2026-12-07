//! Deciding `within` exactly [18.3], where the search of `decide.rs` has not shown it. One
//! alternative is walked place by place against all the alternatives of the wider data at
//! once, as two machines read a tuple together; what a box holds is decided the same way, so
//! the question about a box is a question about data again. Knows nothing of values.

use std::{collections::BTreeSet, sync::Arc};

use super::{
    DataError,
    atoms::Atoms,
    decide::{Asked, Deciding},
    hedge::{Data, Place, Sequence},
    label::Label,
};

/// The most states one `within` may walk through, the questions about what boxes hold
/// counted with it: places reached in the narrower alternative with the sets of places
/// reached in the wider data. It bounds the work of one `within`.
pub(super) const MAX_STATES: usize = 100_000;

/// A place of the wider data: its alternative, and how many places of it are behind.
type At = (usize, usize);

impl Deciding {
    /// Whether every tuple of the alternative `narrow` is in one of the alternatives `wide`.
    pub(super) fn included(
        &mut self,
        narrow: &[Place],
        wide: &[Sequence],
    ) -> Result<bool, DataError> {
        let mut seen: BTreeSet<(usize, BTreeSet<At>)> = BTreeSet::new();
        let mut waiting = vec![(0, reached(wide, (0..wide.len()).map(|of| (of, 0))))];
        while let Some((behind, at)) = waiting.pop() {
            if !seen.insert((behind, at.clone())) {
                continue;
            }
            self.step()?;
            let Some(place) = narrow.get(behind) else {
                // A tuple of `narrow` has ended: one of `wide` must end here too.
                if !at.iter().any(|&(of, behind)| behind == wide[of].len()) {
                    return Ok(false);
                }
                continue;
            };
            let (atoms, run) = match place {
                Place::One(atoms) => (atoms, false),
                Place::Many(atoms) => (atoms, true),
            };
            if run {
                waiting.push((behind + 1, at.clone()));
            }
            let takers: Vec<(At, &Place)> = at
                .iter()
                .filter_map(|&(of, behind)| Some(((of, behind), wide[of].get(behind)?)))
                .collect();
            let sets: Vec<&Atoms> = takers.iter().map(|(_, place)| atoms_of(place)).collect();
            for taken_by in self.ways(atoms, &sets)? {
                let next = takers.iter().zip(&taken_by).filter(|(_, taken)| **taken);
                let next = next.map(|(((of, behind), place), _)| match place {
                    Place::One(_) => (*of, behind + 1),
                    Place::Many(_) => (*of, *behind),
                });
                let after = if run { behind } else { behind + 1 };
                waiting.push((after, reached(wide, next)));
            }
        }
        Ok(true)
    }

    /// The ways an atom of `atoms` can stand among the sets `takers`: for each way some atom
    /// does, which of the sets hold it.
    fn ways(&mut self, atoms: &Atoms, takers: &[&Atoms]) -> Result<BTreeSet<Vec<bool>>, DataError> {
        let mut leaves = vec![(atoms.leaves.clone(), Vec::new())];
        for taker in takers {
            let mut split = Vec::new();
            for (part, held) in leaves {
                let inside = part.meet(&taker.leaves);
                let outside = part.meet(&taker.leaves.complement());
                split.push((inside, with(&held, true)));
                split.push((outside, with(&held, false)));
            }
            split.retain(|(part, _)| !part.is_nothing());
            leaves = split;
        }
        let leaves = leaves.into_iter().filter(|(part, _)| !part.is_nothing());
        let mut ways: BTreeSet<Vec<bool>> = leaves.map(|(_, held)| held).collect();
        // The boxes of each label that is listed somewhere, and of all the other labels.
        let mut labels: BTreeSet<&Label> = atoms.boxes.labels().collect();
        for taker in takers {
            labels.extend(taker.boxes.labels());
        }
        for label in labels {
            let holding: Vec<&Arc<Data>> = takers.iter().map(|t| t.boxes.content(label)).collect();
            ways.extend(self.content_ways(atoms.boxes.content(label), &holding)?);
        }
        let holding: Vec<&Arc<Data>> = takers.iter().map(|t| t.boxes.others()).collect();
        ways.extend(self.content_ways(atoms.boxes.others(), &holding)?);
        Ok(ways)
    }

    /// The ways a tuple of `content` can be among the data `takers`. For plain content the
    /// answer rests on no pair being assumed, and is kept: nested data asks it again at
    /// every layer.
    fn content_ways(
        &mut self,
        content: &Arc<Data>,
        takers: &[&Arc<Data>],
    ) -> Result<Vec<Vec<bool>>, DataError> {
        if !content.is_plain() {
            return self.ways_of_content(content, takers);
        }
        let asked = (
            Asked::about(content),
            takers.iter().map(|taker| Asked::about(taker)).collect(),
        );
        if let Some(ways) = self.ways.get(&asked) {
            return Ok(ways.clone());
        }
        let ways = self.ways_of_content(content, takers)?;
        self.kept.push(content.clone());
        self.kept
            .extend(takers.iter().map(|taker| Arc::clone(taker)));
        self.ways.insert(asked, ways.clone());
        Ok(ways)
    }

    fn ways_of_content(
        &mut self,
        content: &Data,
        takers: &[&Arc<Data>],
    ) -> Result<Vec<Vec<bool>>, DataError> {
        if !self.some(content, &[])? {
            return Ok(Vec::new());
        }
        // What is in all of the first and in none of the second, and which takers hold it.
        let mut parts: Vec<(Data, Vec<&Data>, Vec<bool>)> =
            vec![(content.clone(), Vec::new(), Vec::new())];
        for taker in takers {
            let mut split = Vec::new();
            for (inside, outside, held) in parts {
                let both = inside.meet(taker)?;
                if self.some(&both, &outside)? {
                    split.push((both, outside.clone(), with(&held, true)));
                }
                let mut without = outside;
                without.push(taker);
                if self.some(&inside, &without)? {
                    split.push((inside, without, with(&held, false)));
                }
            }
            parts = split;
        }
        Ok(parts.into_iter().map(|(_, _, held)| held).collect())
    }

    /// Whether some tuple of `inside` is in none of `outside`.
    fn some(&mut self, inside: &Data, outside: &[&Data]) -> Result<bool, DataError> {
        if outside.is_empty() {
            return self.inhabited(inside);
        }
        let all = outside
            .iter()
            .fold(Data::nothing(), |all, data| all.sum(data));
        Ok(!self.content_within(&Arc::new(inside.clone()), &Arc::new(all))?)
    }
}

fn atoms_of(place: &Place) -> &Atoms {
    match place {
        Place::One(atoms) | Place::Many(atoms) => atoms,
    }
}

fn with(held: &[bool], next: bool) -> Vec<bool> {
    let mut held = held.to_vec();
    held.push(next);
    held
}

/// The places of `wide` a tuple may be at when it is at one of `from`: a run may hold no
/// atom, so the place behind a run is reached with it.
fn reached(wide: &[Sequence], from: impl IntoIterator<Item = At>) -> BTreeSet<At> {
    let mut all = BTreeSet::new();
    for (of, mut behind) in from {
        loop {
            all.insert((of, behind));
            match wide[of].get(behind) {
                Some(Place::Many(_)) => behind += 1,
                _ => break,
            }
        }
    }
    all
}
