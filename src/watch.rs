//! Watching files: which of the files it follows changed on disk, told once per burst of
//! writes. It watches their directories, since editors save by writing a new file in place of
//! the old. Knows nothing of nagelfluh.

use std::{
    collections::BTreeSet,
    path::{Path, PathBuf},
    sync::{Arc, Mutex},
    time::Duration,
};

use notify_debouncer_mini::{
    DebounceEventResult, Debouncer, new_debouncer,
    notify::{RecommendedWatcher, RecursiveMode},
};

/// How long the files must be quiet before a change is told: an editor's save is several
/// writes.
const QUIET: Duration = Duration::from_millis(100);

/// Why files cannot be watched.
#[derive(Debug, thiserror::Error)]
#[error("cannot watch {}: {message}", .path.display())]
pub struct WatchError {
    pub path: PathBuf,
    pub message: String,
}

/// See the module comment. Told changes go to the function it is made with, on a thread of its
/// own.
pub struct Watch {
    debouncer: Debouncer<RecommendedWatcher>,
    /// The files followed, as their canonical paths.
    files: Arc<Mutex<BTreeSet<PathBuf>>>,
    directories: BTreeSet<PathBuf>,
}

impl Watch {
    /// A watch following no file yet, telling `changed` the files of each change.
    pub fn new(changed: impl Fn(Vec<PathBuf>) + Send + 'static) -> Result<Watch, WatchError> {
        let files: Arc<Mutex<BTreeSet<PathBuf>>> = Arc::default();
        let followed = Arc::clone(&files);
        let tell = move |result: DebounceEventResult| {
            let Ok(events) = result else { return };
            let followed = followed.lock().expect("no thread panics holding the files");
            let paths = events.into_iter().map(|event| canonical(&event.path));
            let changed_files: BTreeSet<PathBuf> =
                paths.filter(|path| followed.contains(path)).collect();
            if !changed_files.is_empty() {
                changed(changed_files.into_iter().collect());
            }
        };
        let debouncer = new_debouncer(QUIET, tell).map_err(|error| WatchError {
            path: PathBuf::new(),
            message: error.to_string(),
        })?;
        Ok(Watch {
            debouncer,
            files,
            directories: BTreeSet::new(),
        })
    }

    /// Follows `files`, and no other.
    pub fn follow(&mut self, files: &[PathBuf]) -> Result<(), WatchError> {
        let files: BTreeSet<PathBuf> = files.iter().map(|file| canonical(file)).collect();
        let directories: BTreeSet<PathBuf> = files
            .iter()
            .filter_map(|file| file.parent().map(Path::to_path_buf))
            .collect();
        for gone in self.directories.difference(&directories) {
            // A directory that is gone is no longer watched: nothing is left to undo.
            let _ = self.debouncer.watcher().unwatch(gone);
        }
        for new in directories.difference(&self.directories) {
            let watched = self
                .debouncer
                .watcher()
                .watch(new, RecursiveMode::NonRecursive);
            watched.map_err(|error| WatchError {
                path: new.clone(),
                message: error.to_string(),
            })?;
        }
        self.directories = directories;
        *self
            .files
            .lock()
            .expect("no thread panics holding the files") = files;
        Ok(())
    }
}

/// `path` as the file system names it, so that a path told by the watcher and one given are
/// equal; as it is when it cannot be.
fn canonical(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}
