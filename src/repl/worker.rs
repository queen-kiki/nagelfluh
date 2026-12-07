//! The thread that owns the session: it takes one job at a time, each with its `Stop`, and
//! answers with what the job gave and how the session stands after it. Knows the session;
//! nothing of a terminal.

use std::{
    path::PathBuf,
    sync::mpsc::{Receiver, Sender},
};

use nagelfluh_core::run::Stop;

use crate::{
    host::Host,
    session::{Answer, Change, Entered, Line, Session, SessionError, Status},
};

/// What the session is asked to do. Closed: the commands that reach it.
#[derive(Clone, Debug)]
pub enum Job {
    Enter(String),
    /// The type of a term; spelled out, without the names in scope, when `true`.
    Type(String, bool),
    Load(PathBuf),
    Reload,
    Remove(String),
    Browse,
    Show,
    Errors,
    Stale,
}

/// What a job gave.
#[derive(Debug)]
pub enum Done {
    Entered(Result<Entered, SessionError>),
    Typed(Result<Answer, SessionError>, bool),
    Changed(Result<Vec<Change>, SessionError>),
    /// The modules used, and the check of the record of the names defined.
    Browsed(Vec<String>, Result<Answer, SessionError>),
    Shown(String),
    Errors(Option<Box<Answer>>),
    Stale(Vec<Line>),
}

/// How the session stands: what the prompt's status line and its helpers need.
#[derive(Clone, Debug, Default)]
pub struct Standing {
    pub loaded: Option<PathBuf>,
    pub stale: usize,
    /// The loaded file's last version, when it does not check.
    pub broken: Option<Box<Answer>>,
    /// The files to watch.
    pub files: Vec<PathBuf>,
    /// The session's statements, for completion and highlighting.
    pub statements: String,
}

/// A job's answer: what it gave, and how the session stands after it.
#[derive(Debug)]
pub struct Reply {
    pub done: Done,
    pub standing: Standing,
}

/// Runs the session on this thread: each job of `jobs`, answered through `reply`, until `jobs`
/// closes.
pub fn work(host: Host, jobs: Receiver<(Job, Stop)>, reply: impl Fn(Reply)) {
    let mut session = Session::new(host);
    let mut broken = None;
    reply(Reply {
        done: Done::Shown(String::new()),
        standing: standing(&session, &broken),
    });
    for (job, stop) in jobs {
        let done = match job {
            Job::Enter(line) => Done::Entered(session.enter(&line, &stop)),
            Job::Type(term, spelled) => Done::Typed(session.type_of(&term, &stop), spelled),
            Job::Load(path) => {
                broken = None;
                Done::Changed(session.load(&path, &stop))
            }
            Job::Reload => {
                let changes = session.reload(&stop);
                if let Ok(changes) = &changes {
                    broken = changes.iter().find_map(|change| match change {
                        Change::FileBroken(answer) => Some(answer.clone()),
                        _ => None,
                    });
                }
                Done::Changed(changes)
            }
            Job::Remove(name) => Done::Changed(session.remove(&name, &stop)),
            Job::Browse => Done::Browsed(session.modules(), session.browse(&stop)),
            Job::Show => Done::Shown(show(&session)),
            Job::Errors => Done::Errors(broken.clone()),
            Job::Stale => Done::Stale(stale(&session)),
        };
        reply(Reply {
            done,
            standing: standing(&session, &broken),
        });
    }
}

fn standing(session: &Session, broken: &Option<Box<Answer>>) -> Standing {
    Standing {
        loaded: session.loaded().map(PathBuf::from),
        stale: session.stale(),
        broken: broken.clone(),
        files: session.files(),
        statements: session.statements_text(),
    }
}

/// The session as a file: the loaded file's name, then every line typed, stale ones marked.
fn show(session: &Session) -> String {
    let mut text = String::new();
    if let Some(path) = session.loaded() {
        text.push_str(&format!("// {}\n", path.display()));
    }
    for line in session.lines() {
        let mark = match line.status {
            Status::Checks(_) => "",
            Status::Stale(_) => "// stale: ",
        };
        text.push_str(&format!("{mark}{}\n", line.statement.text));
    }
    text
}

fn stale(session: &Session) -> Vec<Line> {
    let lines = session.lines().iter();
    lines
        .filter(|line| matches!(line.status, Status::Stale(_)))
        .cloned()
        .collect()
}

/// Sends `job` to the worker with a new `Stop`, which it gives back to stop that job.
pub fn send(jobs: &Sender<(Job, Stop)>, job: Job) -> Stop {
    let stop = Stop::new();
    // A worker that has ended has nothing to stop; the prompt is closing.
    let _ = jobs.send((job, stop.clone()));
    stop
}
