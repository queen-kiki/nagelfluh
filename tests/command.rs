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
    let source = "def main :: Any = (#a, #b);\n";
    assert_eq!(nf(&[], "runs", source), (true, "#a, #b".into()));
    assert_eq!(nf(&["run"], "runs-named", source), (true, "#a, #b".into()));
}

#[test]
fn a_file_that_does_not_check_is_not_run() {
    let unused_and_wrong =
        "def f :: Atom@1 -> Any = (x :: Atom@1) => x.a;\ndef main :: Any = #a;\n";
    assert_eq!(nf(&[], "wrong", unused_and_wrong), (false, String::new()));
    let nothing = "def main :: Any = #a & #b;\n";
    assert_eq!(nf(&[], "nothing", nothing), (false, String::new()));
}

#[test]
fn a_file_with_givens_is_checked_and_prints_its_types() {
    let source = "given in :: (x: Atom@1);\ndef main :: Atom@1 = in.x;\n";
    let printed = "given in :: x: Atom@1\nmain :: Atom@1";
    assert_eq!(nf(&["check"], "givens", source), (true, printed.into()));
}

/// No values can be supplied for a given on the command line, so such a file is not run.
#[test]
fn a_file_with_givens_is_not_run() {
    let source = "given in :: (x: Atom@1);\ndef main :: Atom@1 = in.x;\n";
    assert_eq!(nf(&["run"], "givens-run", source), (false, String::new()));
}

/// A type the prelude names is written by its name in what `nf` says of the file.
#[test]
fn a_type_is_written_by_the_name_the_prelude_gives_it() {
    let source = "def f :: Any -> Any = x => x;\n";
    assert_eq!(
        nf(&["check"], "any", source),
        (true, "f :: Any -> Any".into())
    );
}

/// `--check-native` runs a file whose native functions keep their declarations as `run` does.
#[test]
fn a_file_is_run_checking_its_natives() {
    let source = "mod tiny_std;\ndef main :: Any = tiny_std.length (tiny_std.text #abc);\n";
    let (ran, printed) = nf(&["run", "--check-native"], "natives", source);
    assert!(ran && printed.contains("int: #3"), "{printed}");
}
