//! The `nf` command on files: a file is checked before it is run, and one that does not check
//! is not run and ends the command with an error.

use std::{fs, process::Command};

/// `nf` on a file holding `source`: whether it succeeded, and what it printed.
fn nf(name: &str, source: &str) -> (bool, String) {
    let path = std::env::temp_dir().join(format!("nagelfluh-command-{name}.nf"));
    fs::write(&path, source).expect("the file is written");
    let output = Command::new(env!("CARGO_BIN_EXE_nf"))
        .arg(&path)
        .output()
        .expect("nf runs");
    let _ = fs::remove_file(&path);
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).trim().to_owned(),
    )
}

#[test]
fn a_file_that_checks_is_run() {
    assert_eq!(nf("runs", "provide 1 + 2\n"), (true, "3".into()));
}

#[test]
fn a_file_that_does_not_check_is_not_run() {
    let unused_and_wrong = "f = (x :: Num) => x.a;\nprovide 1\n";
    assert_eq!(nf("wrong", unused_and_wrong), (false, String::new()));
    assert_eq!(
        nf("nothing", "provide 1.5 & lower Int\n"),
        (false, String::new())
    );
}

#[test]
fn a_file_with_givens_prints_its_type() {
    let source = "in = given (x: Num);\nprovide in.x + 1\n";
    assert_eq!(nf("givens", source), (true, "Num".into()));
}
