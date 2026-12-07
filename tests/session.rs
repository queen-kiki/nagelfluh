//! Sessions: the loaded file and the items typed after it are one file, and a term is answered
//! at its end with its value and type. An item is kept and read by the lines after it; a second
//! definition of a name joins the first, with the warning a file gets, and only `remove` takes
//! lines back; an item that does not check is refused. A line a reload breaks is stale and checks
//! again; a file that no longer checks keeps the last version that did; a file with givens is
//! loaded, its terms checked; `mod` works at the prompt; a session can be stopped; a type and the
//! parts of a value are written with the names in scope.

use std::path::{Path, PathBuf};

use nagelfluh::{
    host::Host,
    parse::{SupplyError, Warning, print, print_type, print_type_with, print_with},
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

/// Keeps the item `line`; its warnings, and what it changed.
fn keep(session: &mut Session, line: &str) -> (Vec<String>, Vec<String>) {
    match session.enter(line, &Stop::new()).unwrap() {
        Entered::Kept {
            answer, changes, ..
        } => (
            answer.warnings.iter().map(Warning::message).collect(),
            changes.iter().map(described).collect(),
        ),
        other => panic!("{line}: {other:?}"),
    }
}

fn described(change: &Change) -> String {
    match change {
        Change::FileBroken(_) => "file broken".into(),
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
        term(&mut session(), "(#a, #b)"),
        ("#a, #b".into(), "#a@1, #b@1".into())
    );
}

#[test]
fn an_item_is_kept_and_read_by_the_lines_after_it() {
    let mut session = session();
    assert_eq!(
        keep(&mut session, "def a :: Atom@1 = #two;"),
        (vec![], vec![])
    );
    assert_eq!(term(&mut session, "(a, #three)").0, "#two, #three");
}

/// As in a file: a second definition of a name joins the first and is warned about.
#[test]
fn a_second_definition_joins_the_first_and_remove_takes_lines_back() {
    let mut session = session();
    keep(&mut session, "def a :: Atom@1 = #two;");
    let (warnings, _) = keep(&mut session, "def a :: Atom@1 = #ten;");
    assert_eq!(warnings, ["multiple definitions of constant"]);
    assert_eq!(term(&mut session, "a").0, "#ten | #two");
    session.remove("a", &Stop::new()).unwrap();
    keep(&mut session, "def a :: Atom@1 = #ten;");
    assert_eq!(term(&mut session, "a").0, "#ten");
}

#[test]
fn an_item_that_does_not_check_is_refused() {
    let mut session = session();
    keep(&mut session, "def a :: Atom@1 = #two;");
    let refused = session
        .enter("def a :: Atom@1 = ();", &Stop::new())
        .unwrap();
    assert!(matches!(refused, Entered::Refused(_)), "{refused:?}");
    assert_eq!(term(&mut session, "a").0, "#two");
}

#[test]
fn a_line_whose_name_is_removed_is_stale_until_it_reads_a_definition_before_it() {
    let mut session = session();
    keep(&mut session, "def a :: Atom@1 = #two;");
    keep(
        &mut session,
        "def b :: Any = ((x :: Atom@1) => (x, #one)) a;",
    );
    let changes = session.remove("a", &Stop::new()).unwrap();
    assert_eq!(
        changes.iter().map(described).collect::<Vec<_>>(),
        ["b stale"]
    );
    assert_eq!(session.stale(), 1);
    assert!(matches!(session.lines()[0].status, Status::Stale(_)));
    // A definition is in scope after it, as in a file: `b` comes first, so it stays stale.
    assert_eq!(
        keep(&mut session, "def a :: Atom@1 = #three;").1,
        Vec::<String>::new()
    );
    assert_eq!(session.stale(), 1);
    session.remove("b", &Stop::new()).unwrap();
    keep(
        &mut session,
        "def b :: Any = ((x :: Atom@1) => (x, #one)) a;",
    );
    assert_eq!(term(&mut session, "b").0, "#three, #one");
}

/// The loaded file and the lines are one file: its private definitions are in scope, and a line
/// defining one of its names joins it.
#[test]
fn the_loaded_file_s_definitions_are_in_scope_and_a_line_joins_them() {
    let directory = Directory::new("joins");
    let path = directory.file(
        "shapes.nf",
        "private def side :: Atom@1 = #two;\ndef area :: Any = (side, side);",
    );
    let mut session = session();
    load(&mut session, &path);
    assert_eq!(term(&mut session, "(area, side)").0, "#two, #two, #two");
    let (warnings, _) = keep(&mut session, "def side :: Atom@1 = #three;");
    assert_eq!(warnings, ["multiple definitions of constant"]);
    assert_eq!(term(&mut session, "side").0, "#three | #two");
}

#[test]
fn a_line_a_reload_breaks_is_stale_and_checks_again() {
    let directory = Directory::new("reload");
    let path = directory.file("f.nf", "def a :: Any = #one;");
    let mut session = session();
    load(&mut session, &path);
    keep(
        &mut session,
        "def b :: Any = ((x :: Atom@1) => (x, #one)) a;",
    );
    directory.file("f.nf", "def a :: Any = ();");
    assert_eq!(reload(&mut session), ["b stale"]);
    assert_eq!(session.stale(), 1);
    directory.file("f.nf", "def a :: Any = #three;");
    assert_eq!(reload(&mut session), ["b checks"]);
    assert_eq!(term(&mut session, "b").0, "#three, #one");
}

#[test]
fn a_file_that_no_longer_checks_keeps_the_last_version_that_did() {
    let directory = Directory::new("broken");
    let path = directory.file("f.nf", "def a :: Any = #one;");
    let mut session = session();
    load(&mut session, &path);
    directory.file("f.nf", "def a :: Any = #one (;");
    assert_eq!(reload(&mut session), ["file broken"]);
    assert_eq!(term(&mut session, "a").0, "#one");
}

/// A term after a given is inside the function the given makes: it is checked, not run.
#[test]
fn a_file_with_givens_is_loaded_and_its_terms_are_checked() {
    let directory = Directory::new("givens");
    let path = directory.file("f.nf", "given x :: lift (#a | #b);\ndef main :: Any = x;");
    let mut session = session();
    load(&mut session, &path);
    let answer = session.type_of("(main, x)", &Stop::new()).unwrap();
    assert!(answer.checks());
    assert_eq!(
        print_type(answer.type_of.as_ref().unwrap()),
        "(#a@1 | #b@1), (#a@1 | #b@1)"
    );
    match session.enter("main", &Stop::new()).unwrap() {
        Entered::Term(answer) => assert!(answer.checks() && answer.value.is_none()),
        other => panic!("{other:?}"),
    }
}

/// The session is a file: `nf check` and `nf run` print of it what they print of one.
#[test]
fn the_session_is_checked_and_run_as_a_file() {
    let mut session = session();
    keep(&mut session, "def main :: Atom@1 = #two;");
    let checked = session.check(&Stop::new()).unwrap();
    let names = checked.names();
    let parsed = checked.parsed.as_ref().unwrap();
    let listed = nagelfluh::parse::listing(parsed, checked.type_of.as_ref().unwrap(), &names);
    assert_eq!(listed, ["main :: #two@1"]);
    let ran = session.run(&Stop::new()).unwrap();
    let main = nagelfluh::parse::main_of(ran.value.as_ref().unwrap()).unwrap();
    assert_eq!(print(&main), "#two");
    assert_eq!(session.shown(), "def main :: Atom@1 = #two;\n");
}

#[test]
fn mod_works_at_the_prompt_and_its_files_are_known() {
    let directory = Directory::new("use");
    let module = directory.file("m.nf", "def x :: Atom@1 = #four;");
    directory.file("n.nf", "def y :: Atom@1 = #two;");
    let path = directory.file("f.nf", "mod m;\ndef main :: Atom@1 = m.x;");
    let mut session = session();
    load(&mut session, &path);
    keep(&mut session, "mod n;");
    assert_eq!(term(&mut session, "(n.y, m.x)").0, "#two, #four");
    assert!(session.files().contains(&module) && session.files().contains(&path));
}

#[test]
fn a_session_can_be_stopped() {
    let stop = Stop::new();
    stop.stop();
    let long: Vec<String> = (0..3000).map(|n| format!("#n{n}")).collect();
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
    keep(&mut session, "def Treat :: Type = lift (#banana | #apple);");
    let typed = |term: &str| {
        let answer = session.type_of(term, &Stop::new()).unwrap();
        let type_of = answer.type_of.clone().unwrap();
        (
            print_type_with(&type_of, &answer.names()),
            print_type(&type_of),
        )
    };
    assert_eq!(typed("smoothie: (#banana | #apple)").0, "smoothie: Treat");
    assert_eq!(typed("(#a, #b)").0, "#a@1, #b@1");
}

#[test]
fn a_value_is_written_with_the_names_in_scope_but_not_as_one() {
    let mut session = session();
    keep(&mut session, "def tau :: Atom@1 = #tau;");
    let value = |session: &mut Session, term: &str| match session.enter(term, &Stop::new()) {
        Ok(Entered::Term(answer)) => print_with(answer.value.as_ref().unwrap(), &answer.names()),
        other => panic!("{term}: {other:?}"),
    };
    assert_eq!(value(&mut session, "(tau, #one)"), "tau, #one");
    assert_eq!(value(&mut session, "tau"), "#tau");
}
