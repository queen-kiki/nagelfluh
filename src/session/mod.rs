//! A session: a host, a loaded file and ephemeral lines written after it, read as one term that
//! ends in what is asked about (`text.rs`). The loaded file's statements are committed;
//! the lines are ephemeral: a line replaces the earlier one of its name, never one of the
//! file's, and when the file comes to define a name a line has, the file's stays. A line that
//! no longer checks after a change before it is stale: it is kept, left out of the file, and
//! checks again by itself once what it reads does. Reloading reads the loaded file again; a
//! version that does not check is reported and the last one that did stays. Every change comes
//! back as data (`Change`). The session reads the loaded file and, through the host, the
//! modules; it never watches, prints or waits. Over 300 lines: one type and its operations.

mod answer;
mod text;

use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    sync::{Arc, Mutex},
};

use nagelfluh_core::{run::Stop, value::Value};

pub use answer::{Answer, Asked};
pub use text::{Statement, StatementKind, Typed, typed};

use crate::{
    host::Host,
    parse::{Environment, Ran, SupplyError, core_environment, message},
};

/// See the module comment.
pub struct Session {
    host: Host,
    environment: Environment,
    file: Option<Loaded>,
    lines: Vec<Line>,
    /// Why each stale line does not check, shared with the host, which tells it where a stale
    /// line's name is read.
    stale: Stale,
}

/// The reasons of the stale lines, by name.
type Stale = Arc<Mutex<BTreeMap<String, String>>>;

/// The loaded file: its path and the statements of the last version that checked.
struct Loaded {
    path: PathBuf,
    statements: Vec<Statement>,
}

/// An ephemeral line and how it stands.
#[derive(Clone, Debug)]
pub struct Line {
    pub statement: Statement,
    pub status: Status,
}

/// Whether a line checks, with its type, or is stale, with what its check said.
#[derive(Clone, Debug)]
pub enum Status {
    Checks(Value),
    Stale(Box<Answer>),
}

/// What changed in a session. Closed: the ways a reload or a new line can change it.
#[derive(Clone, Debug)]
pub enum Change {
    /// The loaded file does not check; the last version that did stays.
    FileBroken(Box<Answer>),
    /// The loaded file now defines the name of this line, which is gone.
    Dropped(String),
    /// The line no longer checks.
    Stale { name: String, answer: Box<Answer> },
    /// The stale line checks again, with this type.
    ChecksAgain { name: String, type_of: Value },
    /// The line checks with another type: for a line whose value is known, another value.
    Retyped { name: String, type_of: Value },
}

/// What a line typed at the prompt did.
#[derive(Clone, Debug)]
pub enum Entered {
    /// A term, answered.
    Term(Box<Answer>),
    /// A statement kept: its answer, whether it replaced a line of its name, and what that
    /// changed in the lines after it.
    Kept {
        name: String,
        kind: StatementKind,
        answer: Box<Answer>,
        replaced: bool,
        changes: Vec<Change>,
    },
    /// A statement that does not check, not kept; a line it would replace stays.
    Refused(Box<Answer>),
}

/// Why a session could not do what it was asked.
#[derive(Debug, thiserror::Error)]
pub enum SessionError {
    #[error("cannot read {}: {message}", .path.display())]
    Unreadable { path: PathBuf, message: String },
    #[error("{} does not check", .path.display())]
    Broken { path: PathBuf, answer: Box<Answer> },
    #[error("{} has givens", .path.display())]
    HasGivens { path: PathBuf },
    #[error("{name} is defined in the loaded file")]
    Committed { name: String },
    #[error("given at the prompt")]
    GivenAtPrompt,
    #[error("no line {name}")]
    NoLine { name: String },
    #[error(transparent)]
    Supply(#[from] SupplyError),
}

impl Session {
    /// A session on `host`, which from now on says where a stale line's name is read.
    pub fn new(mut host: Host) -> Session {
        let stale = Stale::default();
        let told = Arc::clone(&stale);
        host.set_absent(Box::new(move |name| {
            let reasons = told.lock().expect("no thread panics holding the reasons");
            let reason = reasons.get(name)?;
            Some(format!("does not check anymore: {reason}"))
        }));
        Session {
            host,
            environment: core_environment(),
            file: None,
            lines: Vec::new(),
            stale,
        }
    }

    pub fn host(&self) -> &Host {
        &self.host
    }

    /// The loaded file's path.
    pub fn loaded(&self) -> Option<&Path> {
        self.file.as_ref().map(|file| file.path.as_path())
    }

    pub fn lines(&self) -> &[Line] {
        &self.lines
    }

    /// How many lines are stale.
    pub fn stale(&self) -> usize {
        let stale = |line: &&Line| matches!(line.status, Status::Stale(_));
        self.lines.iter().filter(stale).count()
    }

    /// The files a change of which may change the session: the loaded file and the modules the
    /// host read.
    pub fn files(&self) -> Vec<PathBuf> {
        let loaded = self.loaded().map(Path::to_path_buf);
        loaded.into_iter().chain(self.host.files()).collect()
    }

    /// The session as a file that provides `term`: what is committed and the lines that check.
    pub fn text(&self, term: &str) -> String {
        text::file(self.statements(None), term)
    }

    /// The statements of `text`, without a `provide`: what a term typed next is read after.
    pub fn statements_text(&self) -> String {
        text::written(self.statements(None))
    }

    /// Loads the file at `path` in place of the one loaded; the lines are checked again.
    pub fn load(&mut self, path: &Path, stop: &Stop) -> Result<Vec<Change>, SessionError> {
        self.host.serve_beside(path);
        let statements = self.checked_file(path, stop)?;
        self.file = Some(Loaded {
            path: path.to_path_buf(),
            statements,
        });
        self.refresh(stop)
    }

    /// Reads the loaded file again, and checks the lines again against it and the modules as
    /// they are now.
    pub fn reload(&mut self, stop: &Stop) -> Result<Vec<Change>, SessionError> {
        let mut changes = Vec::new();
        if let Some(path) = self.loaded().map(Path::to_path_buf) {
            match self.checked_file(&path, stop) {
                Ok(statements) => {
                    self.file = Some(Loaded { path, statements });
                }
                Err(SessionError::Broken { answer, .. }) => {
                    changes.push(Change::FileBroken(answer))
                }
                Err(error) => return Err(error),
            }
        }
        changes.extend(self.refresh(stop)?);
        Ok(changes)
    }

    /// A line typed at the prompt: a term is answered with its value; a statement is kept
    /// when it checks, in place of the line of its name if there is one.
    pub fn enter(&mut self, line: &str, stop: &Stop) -> Result<Entered, SessionError> {
        match typed(line) {
            Typed::Term(term) => {
                let answer = self.answer(&self.text(&term), Asked::Value, stop)?;
                Ok(Entered::Term(Box::new(answer)))
            }
            Typed::Statement(statement) => self.keep(statement, stop),
        }
    }

    /// The type of `term`, checked and not run.
    pub fn type_of(&self, term: &str, stop: &Stop) -> Result<Answer, SessionError> {
        self.answer(&self.text(term), Asked::Type, stop)
    }

    /// Removes the line `name`; the lines after it are checked again.
    pub fn remove(&mut self, name: &str, stop: &Stop) -> Result<Vec<Change>, SessionError> {
        let Some(position) = self.position(name) else {
            return Err(SessionError::NoLine { name: name.into() });
        };
        self.lines.remove(position);
        self.refresh(stop)
    }

    /// The modules the session uses, by the names they are used under.
    pub fn modules(&self) -> Vec<String> {
        let used = self
            .statements(None)
            .filter(|s| s.kind == StatementKind::Use);
        used.map(|statement| statement.name.clone()).collect()
    }

    /// Every name the session defines with its type: the check of the record of them.
    pub fn browse(&self, stop: &Stop) -> Result<Answer, SessionError> {
        let defined = self
            .statements(None)
            .filter(|statement| statement.kind == StatementKind::Definition);
        let names: Vec<String> = defined
            .map(|statement| format!("{0}: {0}", statement.name))
            .collect();
        let record = match names.is_empty() {
            true => "()".to_owned(),
            false => format!("({})", names.join(", ")),
        };
        self.type_of(&record, stop)
    }

    /// `statement` kept in place of the line of its name, or after the last; refused, and the
    /// line before it back, when it does not check.
    fn keep(&mut self, statement: Statement, stop: &Stop) -> Result<Entered, SessionError> {
        let name = statement.name.clone();
        let kind = statement.kind;
        if self.committed(&name) {
            return Err(SessionError::Committed { name });
        }
        let line = Line {
            statement,
            status: Status::Checks(Value::nothing()),
        };
        let before = self.lines.clone();
        let replaced = match self.position(&name) {
            Some(position) => {
                self.lines[position] = line;
                true
            }
            None => {
                self.lines.push(line);
                false
            }
        };
        let changes = self.refresh(stop)?;
        let position = self.position(&name).expect("the line was kept above");
        if let Status::Stale(answer) = &self.lines[position].status {
            let answer = answer.clone();
            self.lines = before;
            self.tell_stale();
            if answer.parsed.as_ref().is_some_and(|p| !p.givens.is_empty()) {
                return Err(SessionError::GivenAtPrompt);
            }
            return Ok(Entered::Refused(answer));
        }
        let statements = self.statements(Some(position + 1));
        let answer = self.answer(&text::file(statements, &name), Asked::Value, stop)?;
        let changes = changes.into_iter();
        let changes = changes.filter(|change| !names(change, &name)).collect();
        Ok(Entered::Kept {
            name,
            kind,
            answer: Box::new(answer),
            replaced,
            changes,
        })
    }

    /// Drops the lines whose name the file defines, then checks every line in order, each
    /// against what is committed and the lines before it that check.
    fn refresh(&mut self, stop: &Stop) -> Result<Vec<Change>, SessionError> {
        let mut changes = Vec::new();
        let names = self.lines.iter().map(|line| line.statement.name.clone());
        let committed: Vec<String> = names.filter(|name| self.committed(name)).collect();
        for name in committed {
            self.lines.retain(|line| line.statement.name != name);
            changes.push(Change::Dropped(name));
        }
        for position in 0..self.lines.len() {
            let name = self.lines[position].statement.name.clone();
            let statements = self
                .statements(Some(position))
                .chain([&self.lines[position].statement]);
            let source = text::file(statements, &name);
            let answer = self.answer(&source, Asked::Checks, stop)?;
            let status = match (answer.checks(), &answer.type_of) {
                (true, Some(type_of)) => Status::Checks(type_of.clone()),
                _ => Status::Stale(Box::new(answer)),
            };
            changes.extend(change(&name, &self.lines[position].status, &status));
            self.lines[position].status = status;
        }
        self.tell_stale();
        Ok(changes)
    }

    /// Shares why each stale line does not check: its first error, else its first finding.
    fn tell_stale(&self) {
        let reasons = self.lines.iter().filter_map(|line| match &line.status {
            Status::Stale(answer) => Some((line.statement.name.clone(), why(answer))),
            Status::Checks(_) => None,
        });
        *self
            .stale
            .lock()
            .expect("no thread panics holding the reasons") = reasons.collect();
    }

    /// The file at `path` read and checked: its statements, or why not.
    fn checked_file(&self, path: &Path, stop: &Stop) -> Result<Vec<Statement>, SessionError> {
        let source = std::fs::read_to_string(path).map_err(|error| SessionError::Unreadable {
            path: path.to_path_buf(),
            message: error.to_string(),
        })?;
        let answer = answer::answer(
            source,
            answer::Written::File,
            &self.environment,
            &self.host,
            Asked::Checks,
            stop,
        )?;
        if answer.parsed.as_ref().is_some_and(|p| !p.givens.is_empty()) {
            return Err(SessionError::HasGivens {
                path: path.to_path_buf(),
            });
        }
        if !answer.checks() {
            return Err(SessionError::Broken {
                path: path.to_path_buf(),
                answer: Box::new(answer),
            });
        }
        Ok(text::statements(&answer.source))
    }

    fn answer(&self, source: &str, asked: Asked, stop: &Stop) -> Result<Answer, SessionError> {
        let source = source.to_owned();
        Ok(answer::answer(
            source,
            answer::Written::Term,
            &self.environment,
            &self.host,
            asked,
            stop,
        )?)
    }

    /// What is committed, then the lines that check, those before `before` when it is given.
    fn statements(&self, before: Option<usize>) -> impl Iterator<Item = &Statement> {
        let committed = self.file.iter().flat_map(|file| &file.statements);
        let lines = &self.lines[..before.unwrap_or(self.lines.len())];
        let checking = lines
            .iter()
            .filter(|line| matches!(line.status, Status::Checks(_)));
        committed.chain(checking.map(|line| &line.statement))
    }

    /// Whether the loaded file binds `name`.
    fn committed(&self, name: &str) -> bool {
        let statements = self.file.iter().flat_map(|file| &file.statements);
        statements
            .into_iter()
            .any(|statement| statement.name == name)
    }

    fn position(&self, name: &str) -> Option<usize> {
        self.lines
            .iter()
            .position(|line| line.statement.name == name)
    }
}

/// The change from `before` to `after` of the line `name`, if any.
fn change(name: &str, before: &Status, after: &Status) -> Option<Change> {
    let name = name.to_owned();
    match (before, after) {
        (Status::Checks(_), Status::Stale(answer)) => Some(Change::Stale {
            name,
            answer: answer.clone(),
        }),
        (Status::Stale(_), Status::Checks(type_of)) => Some(Change::ChecksAgain {
            name,
            type_of: type_of.clone(),
        }),
        (Status::Checks(was), Status::Checks(type_of)) if was != type_of => Some(Change::Retyped {
            name,
            type_of: type_of.clone(),
        }),
        _ => None,
    }
}

/// Why `answer` does not check, in short.
fn why(answer: &Answer) -> String {
    if let Some(error) = answer.errors.first() {
        return error.to_string();
    }
    let finding = answer.findings.first();
    finding.map_or("does not check".into(), |finding| {
        message(finding.kind, finding.misfit.as_ref(), Ran::OnTypes)
    })
}

/// Whether `change` is about the line `name`.
fn names(change: &Change, name: &str) -> bool {
    match change {
        Change::Dropped(dropped) => dropped == name,
        Change::Stale { name: of, .. }
        | Change::ChecksAgain { name: of, .. }
        | Change::Retyped { name: of, .. } => of == name,
        Change::FileBroken(_) => false,
    }
}
