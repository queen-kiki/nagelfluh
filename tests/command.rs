//! The `nf` command on files: a file is checked before it is run, and one that does not check
//! is not run and ends the command with an error. `nf check` prints the file's givens and
//! definitions with their types.

use std::{fs, process::Command};

/// `nf` with `arguments` before a file holding `source`: whether it succeeded, and what it
/// printed.
fn nf(arguments: &[&str], name: &str, source: &str) -> (bool, String) {
    let path = std::env::temp_dir().join(format!("nagelfluh-command-{name}.nf"));
    fs::write(&path, source).expect("the file is written");
    let output = Command::new(env!("CARGO_BIN_EXE_nf"))
        .args(arguments)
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
    let source = "def main :: Any = (1, 2);\n";
    assert_eq!(nf(&[], "runs", source), (true, "1, 2".into()));
    assert_eq!(nf(&["run"], "runs-named", source), (true, "1, 2".into()));
}

#[test]
fn a_file_that_does_not_check_is_not_run() {
    let unused_and_wrong = "def f :: Num -> Any = (x :: Num) => x.a;\ndef main :: Any = 1;\n";
    assert_eq!(nf(&[], "wrong", unused_and_wrong), (false, String::new()));
    let nothing = "def main :: Any = 1.5 & lower Int;\n";
    assert_eq!(nf(&[], "nothing", nothing), (false, String::new()));
}

#[test]
fn a_file_with_givens_is_checked_and_prints_its_types() {
    let source = "given in :: (x: Num);\ndef main :: Num = in.x;\n";
    let printed = "given in :: x: Num\nmain :: Num";
    assert_eq!(nf(&["check"], "givens", source), (true, printed.into()));
}

/// No values can be supplied for a given on the command line, so such a file is not run.
#[test]
fn a_file_with_givens_is_not_run() {
    let source = "given in :: (x: Num);\ndef main :: Num = in.x;\n";
    assert_eq!(nf(&["run"], "givens-run", source), (false, String::new()));
}
