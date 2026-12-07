//! What was entered at the prompt, kept between sessions in the user's state directory: one
//! entry per line, as a JSON string, since an entry may span lines. Reading it is this file's
//! edge; a history that cannot be read or written is empty, not an error.

use std::path::PathBuf;

/// The most entries kept.
const MAX_ENTRIES: usize = 1000;

/// Where the history is: `nagelfluh/history` in the state directory, else the local data one.
fn path() -> Option<PathBuf> {
    let directory = dirs::state_dir().or_else(dirs::data_local_dir)?;
    Some(directory.join("nagelfluh").join("history"))
}

/// The entries kept, oldest first.
pub fn load() -> Vec<String> {
    let Some(text) = path().and_then(|path| std::fs::read_to_string(path).ok()) else {
        return Vec::new();
    };
    let entries = text
        .lines()
        .filter_map(|line| serde_json::from_str(line).ok());
    entries.collect()
}

/// Keeps the newest `MAX_ENTRIES` of `entries`.
pub fn save(entries: &[String]) {
    let Some(path) = path() else { return };
    let newest = &entries[entries.len().saturating_sub(MAX_ENTRIES)..];
    let lines: Vec<String> = newest
        .iter()
        .filter_map(|entry| serde_json::to_string(entry).ok())
        .collect();
    if let Some(directory) = path.parent() {
        let _ = std::fs::create_dir_all(directory);
    }
    let _ = std::fs::write(path, lines.join("\n") + "\n");
}
