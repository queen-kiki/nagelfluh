//! nagelfluh at a prompt, in a terminal: a `Session` on a thread of its own (`worker.rs`), a
//! `Watch` on its files, the language server's document for highlighting and completion
//! (`assist.rs`), and an inline area at the bottom of the terminal that is redrawn in place
//! while what was entered and answered goes into the scrollback (`view.rs`). A change of a
//! watched file reloads the session quietly; the status line says how it stands. Ctrl-C stops
//! what runs, clears the input, and at an empty prompt asked twice quits; Ctrl-D quits. A
//! thread that sends to a loop that has ended drops what it sends. Over 300 lines: the loop
//! and one handler per event.

mod assist;
mod command;
mod history;
mod input;
mod view;
mod worker;

use std::{
    collections::VecDeque,
    io::{self, Stdout},
    path::PathBuf,
    sync::mpsc::{self, Receiver, RecvTimeoutError, Sender},
    time::{Duration, Instant},
};

use nagelfluh_core::run::Stop;
use ratatui::{
    Terminal, TerminalOptions, Viewport,
    backend::CrosstermBackend,
    crossterm::{
        event::{self, Event as TerminalEvent, KeyCode, KeyEvent, KeyEventKind, KeyModifiers},
        terminal,
    },
    text::Text,
};

use crate::{host::Host, language::Completion, language::TokenKind, watch::Watch};
use assist::{Asking, Assisted};
use command::{Command, command};
use input::{Input, complete};
use worker::{Job, Reply, Standing};

/// How often the bottom area is drawn while nothing happens: the evaluation clock.
const TICK: Duration = Duration::from_millis(100);

/// Why the prompt could not run.
#[derive(Debug, thiserror::Error)]
pub enum ReplError {
    #[error("terminal: {0}")]
    Terminal(#[from] io::Error),
    #[error(transparent)]
    Watch(#[from] crate::watch::WatchError),
}

/// What reaches the prompt's loop, from the threads around it.
enum Event {
    Terminal(TerminalEvent),
    Reply(Box<Reply>),
    Assisted(Assisted),
    FilesChanged,
}

/// A job sent to the session: what stops it, when it began, whether its answer is shown.
struct Running {
    stop: Stop,
    since: Instant,
    shown: bool,
}

/// The prompt's state. See the module comment.
struct Repl {
    terminal: Terminal<CrosstermBackend<Stdout>>,
    input: Input,
    version: u64,
    highlights: Vec<(std::ops::Range<usize>, TokenKind)>,
    completions: Vec<Completion>,
    standing: Standing,
    jobs: Sender<(Job, Stop)>,
    asking: Sender<Asking>,
    watch: Watch,
    running: Option<Running>,
    waiting: VecDeque<(Job, bool)>,
    reload_waiting: bool,
    message: Option<String>,
    quit_asked: bool,
    done: bool,
}

/// Runs the prompt, with `file` loaded when one is given, until it is left.
pub fn run(file: Option<PathBuf>) -> Result<(), ReplError> {
    terminal::enable_raw_mode()?;
    // Made before anything reads the terminal's events: the inline area asks the terminal where
    // its cursor is, and a reader started earlier would take the answer.
    let terminal = Terminal::with_options(
        CrosstermBackend::new(io::stdout()),
        TerminalOptions {
            viewport: Viewport::Inline(view::HEIGHT),
        },
    );
    let terminal = match terminal {
        Ok(terminal) => terminal,
        Err(error) => {
            terminal::disable_raw_mode()?;
            return Err(error.into());
        }
    };
    let (events, received) = mpsc::channel();
    let jobs = start_worker(&events);
    let asking = start_assist(&events);
    start_terminal_events(&events);
    let watched = events.clone();
    let watch = Watch::new(move |_| {
        let _ = watched.send(Event::FilesChanged);
    })?;
    let mut repl = Repl {
        terminal,
        input: Input::with_history(history::load()),
        version: 0,
        highlights: Vec::new(),
        completions: Vec::new(),
        standing: Standing::default(),
        jobs,
        asking,
        watch,
        running: None,
        waiting: VecDeque::new(),
        reload_waiting: false,
        message: None,
        quit_asked: false,
        done: false,
    };
    if let Some(file) = file {
        repl.send(Job::Load(file), true);
    }
    let ran = repl.run(&received);
    history::save(repl.input.history());
    let cleared = repl.terminal.clear();
    terminal::disable_raw_mode()?;
    ran.and(cleared.map_err(ReplError::from))
}

fn start_worker(events: &Sender<Event>) -> Sender<(Job, Stop)> {
    let (jobs, taken) = mpsc::channel();
    let replies = events.clone();
    std::thread::spawn(move || {
        let host = Host::new().with_std();
        worker::work(host, taken, |reply| {
            let _ = replies.send(Event::Reply(Box::new(reply)));
        });
    });
    jobs
}

fn start_assist(events: &Sender<Event>) -> Sender<Asking> {
    let (asking, asked) = mpsc::channel();
    let answers = events.clone();
    std::thread::spawn(move || {
        assist::assist(asked, |assisted| {
            let _ = answers.send(Event::Assisted(assisted));
        });
    });
    asking
}

fn start_terminal_events(events: &Sender<Event>) {
    let events = events.clone();
    std::thread::spawn(move || {
        while let Ok(event) = event::read() {
            if events.send(Event::Terminal(event)).is_err() {
                return;
            }
        }
    });
}

impl Repl {
    fn run(&mut self, events: &Receiver<Event>) -> Result<(), ReplError> {
        while !self.done {
            self.draw()?;
            match events.recv_timeout(TICK) {
                Ok(Event::Terminal(TerminalEvent::Key(key))) if key.kind == KeyEventKind::Press => {
                    self.key(key)?
                }
                Ok(Event::Terminal(_)) | Err(RecvTimeoutError::Timeout) => {}
                Ok(Event::Reply(reply)) => self.reply(*reply)?,
                Ok(Event::Assisted(assisted)) => self.assisted(assisted),
                Ok(Event::FilesChanged) => self.files_changed(),
                Err(RecvTimeoutError::Disconnected) => self.done = true,
            }
        }
        Ok(())
    }

    fn draw(&mut self) -> Result<(), ReplError> {
        let bottom = view::Bottom {
            input: self.input.text(),
            cursor: self.input.cursor(),
            highlights: &self.highlights,
            standing: &self.standing,
            evaluating: self.running.as_ref().map(|running| running.since.elapsed()),
            message: self.message.as_deref(),
            completions: &self.completions,
        };
        self.terminal.draw(|frame| view::draw(frame, &bottom))?;
        Ok(())
    }

    /// Puts `text` into the scrollback, above the bottom area.
    fn print(&mut self, text: Text<'static>) -> Result<(), ReplError> {
        if text.lines.is_empty() {
            return Ok(());
        }
        let width = self.terminal.size()?.width;
        let height = view::height(&text, width);
        self.terminal
            .insert_before(height, |buffer| view::render(text, buffer.area, buffer))?;
        Ok(())
    }

    /// Over 60 lines: one arm per key.
    fn key(&mut self, key: KeyEvent) -> Result<(), ReplError> {
        let control = key.modifiers.contains(KeyModifiers::CONTROL);
        let alt = key.modifiers.contains(KeyModifiers::ALT);
        if !matches!(key.code, KeyCode::Char('c')) || !control {
            self.quit_asked = false;
            self.message = None;
        }
        if !matches!(key.code, KeyCode::Tab) {
            self.completions.clear();
        }
        match key.code {
            KeyCode::Char('c') if control => self.interrupt(),
            KeyCode::Char('d') if control && self.input.is_empty() => self.done = true,
            KeyCode::Char('d') if control => self.edit(Input::delete),
            KeyCode::Char('a') if control => self.input.home(),
            KeyCode::Char('e') if control => self.input.end(),
            KeyCode::Char('k') if control => self.edit(Input::kill_line),
            KeyCode::Char('u') if control => self.edit(Input::clear),
            KeyCode::Char(c) if !control => {
                self.edit(|input| input.insert(c.encode_utf8(&mut [0; 4])))
            }
            KeyCode::Enter if alt || !complete(self.input.text()) => {
                self.edit(|input| input.insert("\n"))
            }
            KeyCode::Enter => self.submit()?,
            KeyCode::Backspace => self.edit(Input::backspace),
            KeyCode::Delete => self.edit(Input::delete),
            KeyCode::Left => self.input.left(),
            KeyCode::Right => self.input.right(),
            KeyCode::Home => self.input.home(),
            KeyCode::End => self.input.end(),
            KeyCode::Up => self.edit(Input::up),
            KeyCode::Down => self.edit(Input::down),
            KeyCode::Tab => self.ask(true),
            _ => {}
        }
        Ok(())
    }

    /// Ctrl-C: stops what runs, else clears the input, else asks, then quits.
    fn interrupt(&mut self) {
        if let Some(running) = &self.running {
            running.stop.stop();
        } else if !self.input.is_empty() {
            self.edit(Input::clear);
        } else if self.quit_asked {
            self.done = true;
        } else {
            self.quit_asked = true;
            self.message = Some("Ctrl-C again quits".into());
        }
    }

    /// An edit of the input, which is then highlighted again.
    fn edit(&mut self, edit: impl FnOnce(&mut Input)) {
        edit(&mut self.input);
        self.highlights.clear();
        self.ask(false);
    }

    /// Asks for the input's highlights, and its completions when `completing`.
    fn ask(&mut self, completing: bool) {
        self.version += 1;
        let _ = self.asking.send(Asking {
            version: self.version,
            statements: self.standing.statements.clone(),
            input: self.input.text().to_owned(),
            cursor: self.input.cursor(),
            loaded: self.standing.loaded.clone(),
            completing,
        });
    }

    fn assisted(&mut self, assisted: Assisted) {
        if assisted.version != self.version {
            return;
        }
        self.highlights = assisted.highlights;
        let Some(completions) = assisted.completions else {
            return;
        };
        let word = self.input.word().1.to_owned();
        let fitting: Vec<Completion> = completions
            .into_iter()
            .filter(|completion| completion.label.starts_with(&word))
            .collect();
        match fitting.as_slice() {
            [one] => self.edit(|input| input.complete_word(&one.label)),
            [] => {}
            many => {
                let shared = shared_start(many.iter().map(|c| c.label.as_str()));
                if shared.len() > word.len() {
                    self.edit(|input| input.complete_word(&shared));
                }
                self.completions = fitting;
            }
        }
    }

    /// Enter on a whole input: into the scrollback, then to the session or done here.
    fn submit(&mut self) -> Result<(), ReplError> {
        let highlights = std::mem::take(&mut self.highlights);
        let text = self.input.take();
        if text.trim().is_empty() {
            return Ok(());
        }
        self.print(view::entered(&text, &highlights))?;
        let job = match command(&text) {
            Command::Line(line) => Job::Enter(line),
            Command::Type(term) => Job::Type(term, false),
            Command::TypeSpelled(term) => Job::Type(term, true),
            Command::Load(path) => Job::Load(path),
            Command::Reload => Job::Reload,
            Command::Remove(name) => Job::Remove(name),
            Command::Browse => Job::Browse,
            Command::Show => Job::Show,
            Command::Save(path) => Job::Save(path),
            Command::Check => Job::Check,
            Command::Run => Job::Run,
            Command::Errors => Job::Errors,
            Command::Stale => Job::Stale,
            Command::Help => return self.print(view::help()),
            Command::Quit => {
                self.done = true;
                return Ok(());
            }
            Command::Unknown(written) => {
                return self.print(view::note(&format!("no command {written}")));
            }
        };
        self.send(job, true);
        Ok(())
    }

    /// Sends `job` to the session, or keeps it until the one running is done.
    fn send(&mut self, job: Job, shown: bool) {
        if self.running.is_some() {
            self.waiting.push_back((job, shown));
            return;
        }
        let stop = worker::send(&self.jobs, job);
        self.running = Some(Running {
            stop,
            since: Instant::now(),
            shown,
        });
    }

    fn reply(&mut self, reply: Reply) -> Result<(), ReplError> {
        let shown = self.running.take().is_some_and(|running| running.shown);
        if self.standing.files != reply.standing.files {
            self.watch.follow(&reply.standing.files)?;
        }
        self.standing = reply.standing;
        if shown {
            self.print(view::done(&reply.done))?;
        }
        if let Some((job, shown)) = self.waiting.pop_front() {
            self.send(job, shown);
        } else if std::mem::take(&mut self.reload_waiting) {
            self.send(Job::Reload, false);
        }
        self.ask(false);
        Ok(())
    }

    /// A watched file changed: the session reloads quietly, now or after what runs.
    fn files_changed(&mut self) {
        match self.running {
            Some(_) => self.reload_waiting = true,
            None => self.send(Job::Reload, false),
        }
    }
}

/// The longest start all of `words` share.
fn shared_start<'a>(mut words: impl Iterator<Item = &'a str>) -> String {
    let Some(first) = words.next() else {
        return String::new();
    };
    let mut shared = first.to_owned();
    for word in words {
        let length = shared
            .chars()
            .zip(word.chars())
            .take_while(|(a, b)| a == b)
            .map(|(a, _)| a.len_utf8())
            .sum();
        shared.truncate(length);
    }
    shared
}
