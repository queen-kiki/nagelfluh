//! `fold function of` (Lean: `Eval.fold`): every box in the data of `of`, innermost first, is
//! replaced by what the function gives for it.
//!
//! Data of finitely many tuples is folded tuple by tuple, exactly. A type is folded as a whole:
//! each set of boxes is given to the function as "some box of these", so the result bounds the
//! fold of every tuple of the type and is not known exactly. A recursive type is folded round
//! after round until a round adds nothing; one that does not settle folds to "some data".

use super::{EvalError, Runner};
use crate::{
    data::{Atom, Atoms, Data, Tuple},
    deep::deep,
    findings::FindingKind,
    value::Value,
};

/// The most tuples a value is folded tuple by tuple; past it, it is folded as a type.
const MAX_FOLDED_TUPLES: usize = 4096;

/// The most rounds the fold of a recursive type is given to settle.
const MAX_FOLD_ROUNDS: usize = 8;

/// The most alternatives the fold of a recursive type may reach before it counts as not
/// settling: a fold that grows each round grows fast.
const MAX_FOLD_ALTERNATIVES: usize = 64;

/// The fold of what a box of a recursive type holds, under way: the content, and what its fold
/// is known to hold so far.
pub(super) struct Folding {
    content: Data,
    so_far: Data,
}

impl Runner {
    pub(super) fn folded(&mut self, function: &Value, of: &Value) -> Result<Value, EvalError> {
        let (data, known) = self.data_of(of);
        match data.tuples(MAX_FOLDED_TUPLES)? {
            Some(tuples) => {
                let mut folded = Value::known(Data::nothing());
                for tuple in &tuples {
                    folded = folded.sum(self.folded_tuple(function, tuple)?);
                }
                let (data, exactly) = self.data_of(&folded);
                Ok(Value::Data {
                    data,
                    known: known && exactly,
                })
            }
            None => Ok(Value::within(self.folded_type(function, &data)?)),
        }
    }

    /// One tuple folded: its leaves as they are, each box replaced.
    fn folded_tuple(&mut self, function: &Value, tuple: &Tuple) -> Result<Value, EvalError> {
        deep(|| {
            let mut folded = Value::known(Data::unit());
            for atom in tuple {
                let next = match atom {
                    Atom::Leaf(_) => Value::known(Data::of_tuple(std::slice::from_ref(atom))),
                    Atom::Box(label, content) => {
                        let inside = self.folded_tuple(function, content)?;
                        let (inside, known) = self.data_of(&inside);
                        let given = Value::Data {
                            data: inside.boxed(label.clone()),
                            known,
                        };
                        self.applied(function, &given)?
                    }
                };
                folded = folded.tuple(next)?;
            }
            Ok(folded)
        })
    }

    /// A bound on the fold of every tuple of `data`.
    fn folded_type(&mut self, function: &Value, data: &Data) -> Result<Data, EvalError> {
        deep(|| {
            let mut folded = Data::nothing();
            for alternative in data.places()? {
                let mut sequence = Data::unit();
                for (atoms, run) in alternative {
                    let atoms = self.folded_atoms(function, &atoms)?;
                    sequence = sequence.tuple(&if run { self.run_of(atoms)? } else { atoms })?;
                }
                folded = folded.sum(&sequence);
            }
            Ok(folded)
        })
    }

    /// The runs of `atoms`, or "some data" when the function gives more than single atoms.
    fn run_of(&mut self, atoms: Data) -> Result<Data, EvalError> {
        match atoms.many() {
            Ok(runs) => Ok(runs),
            Err(_) => {
                self.found(FindingKind::FoldNotSettled, None);
                Ok(Data::anything()?)
            }
        }
    }

    /// A set of atoms folded: its leaves as they are, each set of boxes replaced by what the
    /// function gives for "some box of these".
    fn folded_atoms(&mut self, function: &Value, atoms: &Atoms) -> Result<Data, EvalError> {
        let (leaves, boxes) = atoms.leaves_and_boxes();
        let mut folded = Data::atoms(Atoms::leaves(leaves));
        for (label, content) in boxes {
            let inside = self.folded_content(function, &content)?;
            let given = match label {
                Some(label) => Atoms::boxed(label, inside),
                None => Atoms::any_box(inside),
            };
            let result = self.applied(function, &Value::within(Data::atoms(given)))?;
            folded = folded.sum(&self.data_of(&result).0);
        }
        Ok(folded)
    }

    /// The fold of what a set of boxes holds. A content met again while it is being folded, as
    /// in a recursive type, is what its fold is known to hold so far; rounds repeat until one
    /// adds nothing.
    fn folded_content(&mut self, function: &Value, content: &Data) -> Result<Data, EvalError> {
        if let Some(under_way) = self
            .folding
            .iter()
            .find(|folding| folding.content == *content)
        {
            return Ok(under_way.so_far.clone());
        }
        self.folding.push(Folding {
            content: content.clone(),
            so_far: Data::nothing(),
        });
        let depth = self.folding.len() - 1;
        let mut settled = false;
        for _ in 0..MAX_FOLD_ROUNDS {
            let round = self.folded_type(function, content)?;
            let so_far = &mut self.folding[depth].so_far;
            if round.within(so_far)? {
                settled = true;
                break;
            }
            *so_far = so_far.sum(&round);
            if so_far.places()?.len() > MAX_FOLD_ALTERNATIVES {
                break;
            }
        }
        let folded = self.folding.pop().map(|folding| folding.so_far);
        if !settled {
            self.found(FindingKind::FoldNotSettled, None);
            return Ok(Data::anything()?);
        }
        Ok(folded.unwrap_or_else(Data::nothing))
    }
}
