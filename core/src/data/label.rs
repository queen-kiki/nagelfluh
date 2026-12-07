//! Labels of boxes: a name written in source, or a seal, which no source text can write.
//! Knows nothing of boxes or of how a seal's identity is made.

use std::{
    fmt::{self, Display, Formatter},
    sync::Arc,
};

/// The label of a box; `None` for a box without one.
pub type Label = Option<LabelName>;

/// What a box is labelled with: a name written in source, or a seal, which no source text can
/// write. Boxes under a seal are made and read only by whoever holds the functions of its key.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum LabelName {
    Written(Arc<str>),
    Sealed(Seal),
}

/// A seal, by its identity: the digest of the scope a key is written in, or the name of the
/// native module that made it. Two seals are one when their identities are.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Seal(pub Arc<str>);

/// How many characters of a seal's identity are printed when it is a digest.
const SHOWN_IDENTITY: usize = 8;

impl LabelName {
    /// The name, when it is written.
    pub fn written(&self) -> Option<&str> {
        match self {
            LabelName::Written(name) => Some(name),
            LabelName::Sealed(_) => None,
        }
    }
}

impl<T: Into<Arc<str>>> From<T> for LabelName {
    fn from(name: T) -> Self {
        LabelName::Written(name.into())
    }
}

/// A written name as it is written; a seal as `‹` and its identity, of a digest its start,
/// which does not read back.
impl Display for LabelName {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            LabelName::Written(name) => f.write_str(name),
            LabelName::Sealed(Seal(identity)) => {
                let digest = identity.chars().all(|c| c.is_ascii_hexdigit());
                let shown: String = match digest {
                    true => identity.chars().take(SHOWN_IDENTITY).collect(),
                    false => identity.to_string(),
                };
                write!(f, "‹{shown}›")
            }
        }
    }
}
