//! Sessions: a term is answered with its value and type; a line is kept and read by the lines after
//! it, replaces the line of its name, and is refused when it does not check; a line that a change
//! before it breaks is stale, says so where it is read, and checks again; the loaded file's names
//! are committed, and win over a line's on reload; a file that no longer checks keeps the last
//! version that did; a file with givens is not loaded; `mod` works at the prompt; a session can be
//! stopped; a type and the parts of a value are written with the names in scope.

use std::path::{Path, PathBuf};

use nagelfluh::{
    host::Host,
    parse::{SupplyError, print, print_type, print_type_with, print_with},
    session::{Change, Entered, Session, SessionError, Status},
};
use nagelfluh_core::run::{EvalError, Stop};

/// A directory of its own for a test, removed when dropped.
struct Directory(PathBuf);

impl Directory {
    fn new(test: &str) -> Directory {
        let path =
            std::env::temp_dir().join(format!("nagelfluh-session-{test}-{}", std::process::id()));
        std::fs::create_dir_all(&path).unwrap();
        Directory(path)
    }

    fn file(&self, name: &str, source: &str) -> PathBuf {
        let path = self.0.join(name);
        std::fs::write(&path, source).unwrap();
        path
    }
}

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn session() -> Session {
    Session::new(Host::new().with_std())
}

/// The value and type of the term `line`, printed.
fn term(session: &mut Session, line: &str) -> (String, String) {
    match session.enter(line, &Stop::new()).unwrap() {
        Entered::Term(answer) => {
            assert!(
                answer.checks(),
                "{line}: {:?} {:?}",
                answer.errors,
                answer.findings
            );
            (
                print(answer.value.as_ref().unwrap()),
                print_type(answer.type_of.as_ref().unwrap()),
            )
        }
        other => panic!("{line}: {other:?}"),
    }
}

/// Keeps the statement `line`; whether it replaced one, and the names of what it changed.
fn keep(session: &mut Session, line: &str) -> (bool, Vec<String>) {
    match session.enter(line, &Stop::new()).unwrap() {
        Entered::Kept {
            replaced, changes, ..
        } => (replaced, changes.iter().map(described).collect()),
        other => panic!("{line}: {other:?}"),
    }
}

fn described(change: &Change) -> String {
    match change {
        Change::FileBroken(_) => "file broken".into(),
        Change::Dropped(name) => format!("{name} dropped"),
        Change::Stale { name, .. } => format!("{name} stale"),
        Change::ChecksAgain { name, .. } => format!("{name} checks"),
        Change::Retyped { name, type_of } => format!("{name} :: {}", print_type(type_of)),
    }
}

fn reload(session: &mut Session) -> Vec<String> {
    session
        .reload(&Stop::new())
        .unwrap()
        .iter()
        .map(described)
        .collect()
}

fn load(session: &mut Session, path: &Path) {
    session.load(path, &Stop::new()).unwrap();
}

#[test]
fn a_term_is_answered_with_its_value_and_type() {
    assert_eq!(
        term(&mut session(), "(1, 2)"),
        ("1, 2".into(), "Num, Num".into())
    );
}

#[test]
fn a_line_is_kept_and_read_by_the_lines_after_it() {
    let mut session = session();
    assert_eq!(keep(&mut session, "let a = 2;"), (false, vec![]));
    assert_eq!(term(&mut session, "(a, 3)").0, "2, 3");
}

#[test]
fn a_line_replaces_the_line_of_its_name_and_the_lines_after_it_follow() {
    let mut session = session();
    keep(&mut session, "let a = 2;");
    keep(&mut session, "let b = (a, 1);");
    assert_eq!(
        keep(&mut session, "let a = 10;"),
        (true, vec!["b :: Num, Num".into()])
    );
    assert_eq!(term(&mut session, "b").0, "10, 1");
}

#[test]
fn a_line_that_does_not_check_is_refused_and_the_old_one_stays() {
    let mut session = session();
    keep(&mut session, "let a = 2;");
    let refused = session
        .enter("let a = ((x :: Num) => x) \"x\";", &Stop::new())
        .unwrap();
    assert!(matches!(refused, Entered::Refused(_)), "{refused:?}");
    assert_eq!(term(&mut session, "a").0, "2");
}

#[test]
fn a_line_broken_by_a_change_before_it_is_stale_and_checks_again() {
    let mut session = session();
    keep(&mut session, "let a = 2;");
    keep(&mut session, "let b = ((x :: Num) => (x, 1)) a;");
    assert_eq!(
        keep(&mut session, "let a = \"two\";"),
        (true, vec!["b stale".into()])
    );
    assert_eq!(session.stale(), 1);
    assert!(matches!(session.lines()[1].status, Status::Stale(_)));
    assert_eq!(
        keep(&mut session, "let a = 3;"),
        (true, vec!["b checks".into()])
    );
    assert_eq!(term(&mut session, "b").0, "3, 1");
}

#[test]
fn the_loaded_file_s_definitions_are_in_scope_and_committed() {
    let directory = Directory::new("committed");
    let path = directory.file(
        "shapes.nf",
        "private def side :: Num = 2;\ndef area :: Any = (side, side);",
    );
    let mut session = session();
    load(&mut session, &path);
    assert_eq!(term(&mut session, "(area, side)").0, "2, 2, 2");
    let redefined = session.enter("let side = 3;", &Stop::new());
    assert!(matches!(redefined, Err(SessionError::Committed { name }) if name == "side"));
}

#[test]
fn a_reload_follows_the_file_and_the_file_wins_over_a_line() {
    let directory = Directory::new("reload");
    let path = directory.file("f.nf", "def a :: Any = 1;");
    let mut session = session();
    load(&mut session, &path);
    keep(&mut session, "let b = ((x :: Num) => (x, 1)) a;");
    keep(&mut session, "let c = 5;");
    directory.file("f.nf", "def a :: Any = \"one\";\ndef c :: Num = 7;");
    assert_eq!(reload(&mut session), ["c dropped", "b stale"]);
    assert_eq!(term(&mut session, "c").0, "7");
}

#[test]
fn a_file_that_no_longer_checks_keeps_the_last_version_that_did() {
    let directory = Directory::new("broken");
    let path = directory.file("f.nf", "def a :: Any = 1;");
    let mut session = session();
    load(&mut session, &path);
    directory.file("f.nf", "def a :: Any = 1 (;");
    assert_eq!(reload(&mut session), ["file broken"]);
    assert_eq!(term(&mut session, "a").0, "1");
}

#[test]
fn a_file_with_givens_is_not_loaded() {
    let directory = Directory::new("givens");
    let path = directory.file("f.nf", "given x :: Num;\ndef main :: Num = x;");
    let loaded = session().load(&path, &Stop::new());
    assert!(
        matches!(loaded, Err(SessionError::HasGivens { .. })),
        "{loaded:?}"
    );
}

#[test]
fn mod_works_at_the_prompt_and_its_files_are_known() {
    let directory = Directory::new("use");
    let module = directory.file("m.nf", "def x :: Num = 4;");
    directory.file("n.nf", "def y :: Num = 2;");
    let path = directory.file("f.nf", "mod m;\ndef main :: Num = m.x;");
    let mut session = session();
    load(&mut session, &path);
    keep(&mut session, "mod n;");
    assert_eq!(term(&mut session, "(n.y, m.x)").0, "2, 4");
    assert!(session.files().contains(&module) && session.files().contains(&path));
}

#[test]
fn a_session_can_be_stopped() {
    let stop = Stop::new();
    stop.stop();
    let long: Vec<String> = (0..3000).map(|n| n.to_string()).collect();
    let stopped = session().enter(&long.join(", "), &stop);
    assert!(
        matches!(
            stopped,
            Err(SessionError::Supply(SupplyError::Stopped(
                EvalError::Stopped
            )))
        ),
        "{stopped:?}"
    );
}

#[test]
fn a_type_is_written_with_the_names_in_scope() {
    let mut session = session();
    keep(&mut session, "let Treat = lift (#banana | #apple);");
    let typed = |term: &str| {
        let answer = session.type_of(term, &Stop::new()).unwrap();
        let type_of = answer.type_of.clone().unwrap();
        (
            print_type_with(&type_of, &answer.names()),
            print_type(&type_of),
        )
    };
    assert_eq!(typed("smoothie: (#banana | #apple)").0, "smoothie: Treat");
    assert_eq!(typed("(1, 2)").0, "Num, Num");
}

#[test]
fn a_value_is_written_with_the_names_in_scope_but_not_as_one() {
    let mut session = session();
    keep(&mut session, "let tau = 6.25;");
    let value = |session: &mut Session, term: &str| match session.enter(term, &Stop::new()) {
        Ok(Entered::Term(answer)) => print_with(answer.value.as_ref().unwrap(), &answer.names()),
        other => panic!("{term}: {other:?}"),
    };
    assert_eq!(value(&mut session, "(tau, 1)"), "tau, 1");
    assert_eq!(value(&mut session, "tau"), "6.25");
}
