//! Watching: a change of a followed file is told, with that file; a change of another file in
//! its directory is not.

use std::{sync::mpsc, time::Duration};

use nagelfluh::watch::Watch;

/// Long enough for a file system to tell a write on any machine the tests run on.
const PATIENCE: Duration = Duration::from_secs(5);

#[test]
fn a_change_of_a_followed_file_is_told_and_of_another_not() {
    let directory = std::env::temp_dir().join(format!("nagelfluh-watch-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let followed = directory.join("a.nf");
    let other = directory.join("b.nf");
    std::fs::write(&followed, "provide 1").unwrap();
    std::fs::write(&other, "provide 1").unwrap();
    let (tell, told) = mpsc::channel();
    let mut watch = Watch::new(move |files| tell.send(files).unwrap()).unwrap();
    watch.follow(std::slice::from_ref(&followed)).unwrap();
    std::thread::sleep(Duration::from_millis(300));
    std::fs::write(&other, "provide 2").unwrap();
    std::fs::write(&followed, "provide 2").unwrap();
    let files = told.recv_timeout(PATIENCE).unwrap();
    assert_eq!(files, [followed.canonicalize().unwrap()]);
    std::fs::remove_dir_all(&directory).unwrap();
}
