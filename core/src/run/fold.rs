//! `fold function of` [24.12]: every box in the data of `of`, innermost first, is
//! replaced by what the function gives for it.
//!
//! Data of finitely many tuples is folded tuple by tuple, exactly. A type is folded as a whole:
//! each set of boxes is given to the function as "some box of these", so the result bounds the
//! fold of every tuple of the type and is not known exactly. In a recursive type, a box met
//! again folds to what the function gives on all it takes, so one pass is enough.
//!
//! A fold of something is something when the function gives something for something within
//! every piece it is handed [29.10]; else the fold may be nothing.

use super::{EvalError, Runner};
use crate::{
    data::{Atom, Atoms, Data},
    deep::deep,
    value::Value,
};

/// The most tuples a value is folded tuple by tuple; past it, it is folded as a type.
const MAX_FOLDED_TUPLES: usize = 4096;

/// What a box holds, while it is being folded: met again inside itself, as in a recursive
/// type, it is not gone into again.
pub(super) struct Folding {
    content: Data,
}

impl Runner {
    pub(super) fn folded(&mut self, function: &Value, of: &Value) -> Result<Value, EvalError> {
        let (data, known) = self.data_of(of);
        let (folded, exactly, every) = match data.tuples(MAX_FOLDED_TUPLES)? {
            Some(tuples) => {
                let mut folded = Value::known(Data::nothing());
                let mut every = true;
                for tuple in &tuples {
                    let one = self.folded_tuple(function, tuple, known)?;
                    every &= one.data_present()?;
                    folded = folded.sum(one);
                }
                let (data, exactly) = self.data_of(&folded);
                (data, known && exactly, every)
            }
            None => {
                let result = self.result_of(function)?;
                let (data, every) = self.folded_type(function, &data, &result)?;
                (data, false, every)
            }
        };
        Ok(if exactly {
            Value::known(folded)
        } else if every && of.data_present()? {
            Value::within(folded)
        } else {
            Value::within(folded).or_nothing()
        })
    }

    /// One tuple folded: its leaves as they are, each box replaced. Of a value that is not
    /// `known`, the function is given something within each box, so that its answer stands
    /// for every value the tuple may be part of [24.12]; the fold is then a bound, and may be
    /// larger than the model's.
    fn folded_tuple(
        &mut self,
        function: &Value,
        tuple: &[Atom],
        known: bool,
    ) -> Result<Value, EvalError> {
        deep(|| {
            let mut folded = Value::known(Data::unit());
            for atom in tuple {
                let next = match atom {
                    Atom::Leaf(_) => Value::known(Data::of_tuple(std::slice::from_ref(atom))),
                    Atom::Box(label, content) => {
                        let inside = self.folded_tuple(function, content, known)?;
                        let (inside, exactly) = self.data_of(&inside);
                        let given = Value::Data {
                            data: inside.boxed(label.clone()),
                            known: known && exactly,
                        };
                        self.applied(function, &given)?
                    }
                };
                folded = folded.tuple(next)?;
            }
            Ok(folded)
        })
    }

    /// A bound on the fold of every tuple of `data`, and whether the fold of every tuple is
    /// certainly something: the function gave something for something within every set of
    /// boxes it was handed [24.12], [29.10]. `result` is what the function gives on all it
    /// takes: what any folded box is within.
    fn folded_type(
        &mut self,
        function: &Value,
        data: &Data,
        result: &Data,
    ) -> Result<(Data, bool), EvalError> {
        deep(|| {
            let mut folded = Data::nothing();
            let mut every = true;
            for alternative in data.places()? {
                let mut sequence = Data::unit();
                for (atoms, run) in alternative {
                    let (atoms, present) = self.folded_atoms(function, &atoms, result)?;
                    every &= present;
                    let place = if run { self.run_of(atoms)? } else { atoms };
                    sequence = sequence.tuple(&place)?;
                }
                folded = folded.sum(&sequence);
            }
            Ok((folded, every))
        })
    }

    /// The runs of `atoms`, or "some data" when the function gives more than single atoms.
    /// Either way a run of what is something is something.
    fn run_of(&mut self, atoms: Data) -> Result<Data, EvalError> {
        Ok(match atoms.many_at_once() {
            Ok(runs) => runs,
            Err(_) => Data::anything()?,
        })
    }

    /// A set of atoms folded: its leaves as they are, each set of boxes replaced by what the
    /// function gives for "some box of these"; and whether it gives something for each.
    fn folded_atoms(
        &mut self,
        function: &Value,
        atoms: &Atoms,
        result: &Data,
    ) -> Result<(Data, bool), EvalError> {
        let (leaves, boxes) = atoms.leaves_and_boxes();
        let mut folded = Data::atoms(Atoms::leaves(leaves));
        let mut every = true;
        for (label, content) in boxes {
            let (inside, present) = self.folded_content(function, &content, result)?;
            let given = match label {
                Some(label) => Atoms::boxed(label, inside),
                None => Atoms::any_box(inside),
            };
            let given = self.applied(function, &Value::within(Data::atoms(given)))?;
            every &= present && given.data_present()?;
            folded = folded.sum(&self.data_of(&given).0);
        }
        Ok((folded, every))
    }

    /// The fold of what a set of boxes holds, and whether the fold of every tuple of it is
    /// certainly something. One pass is enough: a content met again inside itself, as in a
    /// recursive type, folds to its places with every box in them replaced by the function's
    /// result, since folding a recursive type stays within a type when folding one more layer
    /// does [16.5].
    fn folded_content(
        &mut self,
        function: &Value,
        content: &Data,
        result: &Data,
    ) -> Result<(Data, bool), EvalError> {
        let under_way = |folding: &Folding| folding.content == *content;
        if self.folding.iter().any(under_way) {
            return Ok((self.with_boxes_folded(content, result)?, true));
        }
        self.folding.push(Folding {
            content: content.clone(),
        });
        let folded = self.folded_type(function, content, result);
        self.folding.pop();
        folded
    }

    /// The places of `content` with every box in them replaced by `result`.
    fn with_boxes_folded(&mut self, content: &Data, result: &Data) -> Result<Data, EvalError> {
        let mut folded = Data::nothing();
        for alternative in content.places()? {
            let mut sequence = Data::unit();
            for (atoms, run) in alternative {
                let (leaves, boxes) = atoms.leaves_and_boxes();
                let mut atoms = Data::atoms(Atoms::leaves(leaves));
                if !boxes.is_empty() {
                    atoms = atoms.sum(result);
                }
                let place = if run { self.run_of(atoms)? } else { atoms };
                sequence = sequence.tuple(&place)?;
            }
            folded = folded.sum(&sequence);
        }
        Ok(folded)
    }

    /// The data a function gives on all it takes. What it drops there is not recorded here:
    /// it is where the function is written.
    fn result_of(&mut self, function: &Value) -> Result<Data, EvalError> {
        let parameter = function.sure().domain()?.bounded()?;
        let before = self.drops;
        self.asking += 1;
        let result = self.apply(function, &parameter);
        self.asking -= 1;
        self.drops = before;
        Ok(result?.data_part())
    }
}
