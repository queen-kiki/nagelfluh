//! The whole-track values of a residual program, computed once per edit by the host: each
//! `TrackSource` in order, an input's value from the host, a constant's `track` realisation
//! through a memo the host keeps, keyed by what the value is computed from (rule 22: the operation
//! and the identities of its arguments, never names or formatting). Knows the residual program
//! and module constants, not how frames are evaluated.

use std::{
    collections::HashMap,
    hash::{DefaultHasher, Hasher},
};

use nagelfluh_module::{RealisationError, Value};

use crate::{
    builtin::module_constant,
    residual::{TrackArgument, TrackSource},
};

/// Whole-track values computed so far, by the identity of what they were computed from: the
/// operation and the identities of its arguments, numbers by their bits, the values the host
/// binds to inputs by `Value::identity`. A host keeps it across edits, so an edit computes only
/// what it changed.
#[derive(Default)]
pub struct TrackMemo {
    values: HashMap<blake3::Hash, Value>,
}

impl TrackMemo {
    /// How many values it holds.
    pub fn len(&self) -> usize {
        self.values.len()
    }

    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }
}

/// The value the host binds to an input of a base type, by the source's name.
pub type TrackInputs<'a> = &'a dyn Fn(&str) -> Option<Value>;

/// Why the whole-track values could not be computed.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum TrackError {
    #[error("no value for input {name}")]
    NotGiven { name: String },
    #[error("{name} is not a module's constant")]
    NotAConstant { name: String },
    #[error(transparent)]
    Realisation(#[from] RealisationError),
}

/// Every whole-track value, in order, each computed only when `memo` does not hold it.
pub(crate) fn track_values(
    sources: &[TrackSource],
    inputs: TrackInputs,
    memo: &mut TrackMemo,
) -> Result<Vec<Value>, TrackError> {
    let mut values: Vec<Value> = Vec::with_capacity(sources.len());
    let mut keys: Vec<blake3::Hash> = Vec::with_capacity(sources.len());
    for source in sources {
        let (value, key) = match source {
            TrackSource::Input(input) => {
                let value = inputs(&input.name).ok_or_else(|| TrackError::NotGiven {
                    name: input.name.to_string(),
                })?;
                let mut identity = DefaultHasher::new();
                value.identity(&mut identity);
                let mut key = blake3::Hasher::new();
                key.update(b"input");
                key.update(&identity.finish().to_le_bytes());
                (value, key.finalize())
            }
            TrackSource::Apply {
                primitive,
                arguments,
            } => {
                let constant = module_constant(primitive.as_ref()).ok_or_else(|| {
                    TrackError::NotAConstant {
                        name: primitive.name().to_owned(),
                    }
                })?;
                let key = apply_key(&constant.module, &constant.name, arguments, &keys);
                let value = match memo.values.get(&key) {
                    Some(value) => value.clone(),
                    None => {
                        let arguments: Vec<Value> = arguments
                            .iter()
                            .map(|argument| match argument {
                                TrackArgument::Numbers(x) => {
                                    Value::Number(x.iter().map(|&v| f64::from(v)).collect())
                                }
                                TrackArgument::Handle(i) => values[*i].clone(),
                            })
                            .collect();
                        let value = constant.compute_track(&arguments)?;
                        memo.values.insert(key, value.clone());
                        value
                    }
                };
                (value, key)
            }
        };
        values.push(value);
        keys.push(key);
    }
    Ok(values)
}

/// The identity of an application: the module and constant, then each argument, numbers by
/// their bits, whole-track values by their own identities `keys`.
fn apply_key(
    module: &str,
    name: &str,
    arguments: &[TrackArgument],
    keys: &[blake3::Hash],
) -> blake3::Hash {
    let mut key = blake3::Hasher::new();
    key.update(b"apply");
    for part in [module, name] {
        key.update(&part.len().to_le_bytes());
        key.update(part.as_bytes());
    }
    for argument in arguments {
        match argument {
            TrackArgument::Numbers(x) => {
                key.update(b"n");
                key.update(&x.len().to_le_bytes());
                x.iter().for_each(|v| {
                    key.update(&v.to_bits().to_le_bytes());
                });
            }
            TrackArgument::Handle(i) => {
                key.update(b"h");
                key.update(keys[*i].as_bytes());
            }
        }
    }
    key.finalize()
}
