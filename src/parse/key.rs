//! Keys. `key` is the pair of functions of the scope it is written in, `(seal: .., open: ..)`:
//! `seal` puts a value in a box under the scope's seal, `open` reads what such boxes hold. A
//! scope is a function's body, or a whole program; its seal is the digest of the scope's
//! program, so the same function gives the same key on every call, and a function written alike
//! elsewhere gives the same key too. A native module's key is sealed by the module's name,
//! which no digest is. Sealing a type gives the type of the sealed values. Knows the core's
//! programs; nothing of syntax.

use std::{
    hash::{Hash, Hasher},
    sync::Arc,
};

use nagelfluh_core::{
    data::{LabelName, Seal},
    program::{Program, Written},
};

use super::ANY;

/// The name that is the key of its scope.
pub const KEY: &str = "key";

/// The labels of the pair.
const SEAL: &str = "seal";
const OPEN: &str = "open";

/// The seal of the scope being resolved, until its program and so its identity are known. No
/// digest and no module's name is empty.
pub fn pending() -> Seal {
    Seal(Arc::from(""))
}

/// The seal of a native module's key.
pub fn native(module: &str) -> Seal {
    Seal(Arc::from(format!("native {module}")))
}

/// `(seal: x => ‹s›: x, open: x => x.‹s›)` under `seal`.
pub fn pair(seal: &Seal) -> Program {
    let label = LabelName::Sealed(seal.clone());
    let sealing = Program::Boxed {
        label: Some(label.clone()),
        content: Arc::new(Program::Variable(0)),
    };
    let opening = Program::Get {
        label,
        of: Arc::new(Program::Variable(0)),
    };
    let field = |name: &str, body: Program| Program::Boxed {
        label: Some(name.into()),
        content: Arc::new(Program::Lambda {
            parameter: Written(Arc::from("x")),
            domain: Arc::new(Program::Constant(ANY.clone())),
            body: Arc::new(body),
        }),
    };
    Program::Tuple(
        Arc::new(field(SEAL, sealing)),
        Arc::new(field(OPEN, opening)),
    )
}

/// `scope` with the keys written in it, outside the functions inside it, sealed by its digest.
/// Of a function, the keys of its domain belong to the scope around it.
pub fn sealed(scope: Program) -> Program {
    let seal = digest(&scope);
    match &scope {
        Program::Lambda {
            parameter,
            domain,
            body,
        } => Program::Lambda {
            parameter: parameter.clone(),
            domain: domain.clone(),
            body: Arc::new(body.resealed(&pending(), &seal)),
        },
        other => other.resealed(&pending(), &seal),
    }
}

/// A whole program sealed: its scope, then the keys left outside every function in it, those
/// of the domain of a program that is a function, by the digest of the whole.
pub fn sealed_program(program: Program) -> Program {
    let scoped = sealed(program);
    let seal = digest(&scoped);
    scoped.resealed(&pending(), &seal)
}

/// The digest of a program: BLAKE3 over what equality compares.
fn digest(program: &Program) -> Seal {
    let mut hasher = Blake3(blake3::Hasher::new());
    program.hash(&mut hasher);
    Seal(Arc::from(hasher.0.finalize().to_hex().as_str()))
}

/// `Hash` feeding BLAKE3, for a digest longer than `Hasher::finish` gives.
struct Blake3(blake3::Hasher);

impl Hasher for Blake3 {
    fn write(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }

    fn finish(&self) -> u64 {
        let digest = self.0.finalize();
        let (first, _) = digest.as_bytes().split_at(size_of::<u64>());
        u64::from_le_bytes(
            first
                .try_into()
                .expect("a digest is longer than eight bytes"),
        )
    }
}
