//! The buffers of the process, by the BLAKE3 digest of their bytes: a buffer is stored once and
//! never changes. Knows bytes; nothing of layouts or of the core.

use std::{
    collections::HashMap,
    sync::{Arc, LazyLock, Mutex},
};

static BUFFERS: LazyLock<Mutex<HashMap<String, Arc<[u8]>>>> = LazyLock::new(Mutex::default);

/// Stores `bytes`; their digest, as hex.
pub fn store(bytes: Vec<u8>) -> String {
    let digest = blake3::hash(&bytes).to_hex().to_string();
    let mut buffers = BUFFERS
        .lock()
        .expect("no thread panics holding the buffers");
    buffers
        .entry(digest.clone())
        .or_insert_with(|| bytes.into());
    digest
}

/// The bytes stored under `digest`.
pub fn bytes(digest: &str) -> Option<Arc<[u8]>> {
    let buffers = BUFFERS
        .lock()
        .expect("no thread panics holding the buffers");
    buffers.get(digest).cloned()
}
