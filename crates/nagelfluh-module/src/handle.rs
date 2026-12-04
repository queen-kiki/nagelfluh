//! A handle: a value of a base type declared by some module, whose payload only the crates that
//! agree on its Rust type look into. The language sees the type's name and an identity.
//!
//! Two modules exchange a value by agreeing on the payload's Rust type, which lives where both
//! can name it without depending on each other: `viz-data` for number-shaped values (sound,
//! spectra, curve, events), `viz-gpu` for GPU values. A payload of the wrong Rust type is a
//! typed error naming the module that made it and the one that wanted it, never a panic.

use std::{
    any::{Any, type_name},
    fmt,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

#[derive(Clone)]
pub struct Handle {
    ty: Arc<str>,
    made_by: Arc<str>,
    id: u64,
    payload: Arc<dyn Any + Send + Sync>,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum HandleError {
    #[error("{wanted_by} wants a {expected} in a {ty}, {made_by} made something else")]
    WrongPayload {
        ty: String,
        made_by: String,
        wanted_by: String,
        expected: &'static str,
    },
}

impl Handle {
    /// A handle of the base type `ty`, made by the module `made_by`.
    pub fn new<T: Any + Send + Sync>(ty: &str, made_by: &str, payload: T) -> Handle {
        Handle {
            ty: ty.into(),
            made_by: made_by.into(),
            id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
            payload: Arc::new(payload),
        }
    }

    /// The calculus type this handle inhabits.
    pub fn ty(&self) -> &str {
        &self.ty
    }

    /// The same for the same handle and its clones: a memo key.
    pub fn id(&self) -> u64 {
        self.id
    }

    /// The payload as a `T`, for the module `wanted_by`.
    pub fn payload<T: Any>(&self, wanted_by: &str) -> Result<&T, HandleError> {
        self.payload
            .downcast_ref::<T>()
            .ok_or_else(|| HandleError::WrongPayload {
                ty: self.ty.to_string(),
                made_by: self.made_by.to_string(),
                wanted_by: wanted_by.to_owned(),
                expected: type_name::<T>(),
            })
    }
}

impl PartialEq for Handle {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl fmt::Debug for Handle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} #{} from {}", self.ty, self.id, self.made_by)
    }
}
