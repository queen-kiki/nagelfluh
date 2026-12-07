//! A session: a host, a loaded file and the items typed at the prompt after it, read as one file
//! (`text.rs`); a term asked about is read at its end. An item typed is what it would be in the
//! file: a second definition of a name joins the first, with the warnings a file gets, and only
//! `remove` takes a line back. A line that a reload breaks is stale: it is left out of the file
//! and checks again by itself once what it reads does. Reloading reads the loaded file again; a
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
    parse::{
        Environment, Ran, StatementKind as Kind, SupplyError, core_environment, message, outline,
    },
};

use answer::Written;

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

/// The loaded file: its path and the source of the last version that checked.
struct Loaded {
    path: PathBuf,
    source: String,
}

/// A line typed at the prompt and how it stands.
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

/// What changed in a session. Closed: the ways a reload or a line can change it.
#[derive(Clone, Debug)]
pub enum Change {
    /// The loaded file does not check; the last version that did stays.
    FileBroken(Box<Answer>),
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
    /// An item kept: the answer for the name it binds, and what that changed in the lines.
    Kept {
        name: String,
        kind: StatementKind,
        answer: Box<Answer>,
        changes: Vec<Change>,
    },
    /// An item that does not check, not kept.
    Refused(Box<Answer>),
}

/// Why a session could not do what it was asked.
#[derive(Debug, thiserror::Error)]
pub enum SessionError {
    #[error("cannot read {}: {message}", .path.display())]
    Unreadable { path: PathBuf, message: String },
    #[error("{} does not check", .path.display())]
    Broken { path: PathBuf, answer: Box<Answer> },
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

    /// The session as a file: the loaded file and the lines that check.
    pub fn source(&self) -> String {
        self.source_before(None)
    }

    /// The session as a file with every line, a stale one as a comment: what `:show` prints and
    /// `:save` writes.
    pub fn shown(&self) -> String {
        let loaded = self.file.as_ref().map_or("", |file| file.source.as_str());
        let mut text = text::file(loaded, []);
        for line in &self.lines {
            let mark = match line.status {
                Status::Checks(_) => "",
                Status::Stale(_) => "// stale: ",
            };
            text.push_str(&format!("{mark}{}\n", line.statement.text));
        }
        text
    }

    /// Loads the file at `path` in place of the one loaded; the lines are checked again.
    pub fn load(&mut self, path: &Path, stop: &Stop) -> Result<Vec<Change>, SessionError> {
        self.host.serve_beside(path);
        let source = self.checked_file(path, stop)?;
        self.file = Some(Loaded {
            path: path.to_path_buf(),
            source,
        });
        self.refresh(stop)
    }

    /// Reads the loaded file again, and checks the lines again against it and the modules as
    /// they are now.
    pub fn reload(&mut self, stop: &Stop) -> Result<Vec<Change>, SessionError> {
        let mut changes = Vec::new();
        if let Some(path) = self.loaded().map(Path::to_path_buf) {
            match self.checked_file(&path, stop) {
                Ok(source) => self.file = Some(Loaded { path, source }),
                Err(SessionError::Broken { answer, .. }) => {
                    changes.push(Change::FileBroken(answer))
                }
                Err(error) => return Err(error),
            }
        }
        changes.extend(self.refresh(stop)?);
        Ok(changes)
    }

    /// A line typed at the prompt: a term is answered with its value; an item is kept when it
    /// checks.
    pub fn enter(&mut self, line: &str, stop: &Stop) -> Result<Entered, SessionError> {
        match typed(line) {
            Typed::Term(term) => {
                let start = self.source().len();
                let mut answer = self.asked(&term, Asked::Value, stop)?;
                answer
                    .warnings
                    .retain(|warning| warning.span.start >= start);
                Ok(Entered::Term(Box::new(answer)))
            }
            Typed::Statement(statement) => self.keep(statement, stop),
        }
    }

    /// The type of `term`, checked and not run.
    pub fn type_of(&self, term: &str, stop: &Stop) -> Result<Answer, SessionError> {
        self.asked(term, Asked::Type, stop)
    }

    /// The session as a file checked: its root's type and its givens, what `nf check` prints.
    pub fn check(&self, stop: &Stop) -> Result<Answer, SessionError> {
        self.whole(Asked::Type, stop)
    }

    /// The session as a file run: its record, whose `main` is what `nf run` prints.
    pub fn run(&self, stop: &Stop) -> Result<Answer, SessionError> {
        self.whole(Asked::Value, stop)
    }

    /// Removes every line typed that binds `name`; the lines after are checked again.
    pub fn remove(&mut self, name: &str, stop: &Stop) -> Result<Vec<Change>, SessionError> {
        let before = self.lines.len();
        self.lines.retain(|line| line.statement.name != name);
        if self.lines.len() == before {
            return Err(SessionError::NoLine { name: name.into() });
        }
        self.refresh(stop)
    }

    /// The modules the session uses, by the names they are used under.
    pub fn modules(&self) -> Vec<String> {
        let found = outline(&self.source());
        let modules = found.uses.into_iter().filter(|used| used.kind == Kind::Mod);
        modules.map(|used| used.name).collect()
    }

    /// Every name the session defines with its type: the check of the record of them.
    pub fn browse(&self, stop: &Stop) -> Result<Answer, SessionError> {
        let found = outline(&self.source());
        let mut names: Vec<String> = Vec::new();
        for definition in found.definitions {
            if !names.contains(&definition.name) {
                names.push(definition.name);
            }
        }
        let fields: Vec<String> = names.iter().map(|name| format!("{name}: {name}")).collect();
        let record = match fields.is_empty() {
            true => "()".to_owned(),
            false => format!("({})", fields.join(", ")),
        };
        self.type_of(&record, stop)
    }

    /// `statement` kept after the lines; refused when it does not check, with the lines as they
    /// were. Its answer is the value of the name it binds, with the warnings the item has.
    fn keep(&mut self, statement: Statement, stop: &Stop) -> Result<Entered, SessionError> {
        let name = statement.name.clone();
        let kind = statement.kind;
        let start = self.source().len();
        self.lines.push(Line {
            statement,
            status: Status::Checks(Value::nothing()),
        });
        let changes = self.refresh(stop)?;
        let last = self.lines.len() - 1;
        if let Status::Stale(answer) = &self.lines[last].status {
            let answer = answer.clone();
            self.lines.pop();
            self.tell_stale();
            return Ok(Entered::Refused(answer));
        }
        let term = match name.is_empty() {
            true => "()",
            false => name.as_str(),
        };
        let mut answer = self.asked(term, Asked::Value, stop)?;
        answer
            .warnings
            .retain(|warning| warning.span.start >= start);
        let changes = changes.into_iter();
        let changes = changes.filter(|change| !names(change, &name)).collect();
        Ok(Entered::Kept {
            name,
            kind,
            answer: Box::new(answer),
            changes,
        })
    }

    /// Checks every line in order, each against the loaded file and the lines before it that
    /// check.
    fn refresh(&mut self, stop: &Stop) -> Result<Vec<Change>, SessionError> {
        let mut changes = Vec::new();
        for position in 0..self.lines.len() {
            let name = self.lines[position].statement.name.clone();
            let before = self.source_before(Some(position));
            let file = text::file(&before, [&self.lines[position].statement]);
            let answer = self.answer(format!("{file}()"), Written::Session, Asked::Checks, stop)?;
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

    /// The source of the file at `path` when it checks, or why not.
    fn checked_file(&self, path: &Path, stop: &Stop) -> Result<String, SessionError> {
        let source = std::fs::read_to_string(path).map_err(|error| SessionError::Unreadable {
            path: path.to_path_buf(),
            message: error.to_string(),
        })?;
        let answer = self.answer(source, Written::File, Asked::Checks, stop)?;
        if !answer.checks() {
            return Err(SessionError::Broken {
                path: path.to_path_buf(),
                answer: Box::new(answer),
            });
        }
        Ok(answer.source)
    }

    /// `term` read at the end of the session, asked `asked`.
    fn asked(&self, term: &str, asked: Asked, stop: &Stop) -> Result<Answer, SessionError> {
        self.answer(
            format!("{}{term}", self.source()),
            Written::Session,
            asked,
            stop,
        )
    }

    /// The session as a file, asked `asked`.
    fn whole(&self, asked: Asked, stop: &Stop) -> Result<Answer, SessionError> {
        self.answer(self.source(), Written::File, asked, stop)
    }

    fn answer(
        &self,
        source: String,
        written: Written,
        asked: Asked,
        stop: &Stop,
    ) -> Result<Answer, SessionError> {
        let environment = &self.environment;
        Ok(answer::answer(
            source,
            written,
            environment,
            &self.host,
            asked,
            stop,
        )?)
    }

    /// The loaded file, then the lines that check, those before `before` when it is given.
    fn source_before(&self, before: Option<usize>) -> String {
        let loaded = self.file.as_ref().map_or("", |file| file.source.as_str());
        let lines = &self.lines[..before.unwrap_or(self.lines.len())];
        let checking = lines
            .iter()
            .filter(|line| matches!(line.status, Status::Checks(_)));
        text::file(loaded, checking.map(|line| &line.statement))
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
        Change::Stale { name: of, .. }
        | Change::ChecksAgain { name: of, .. }
        | Change::Retyped { name: of, .. } => of == name,
        Change::FileBroken(_) => false,
    }
}
