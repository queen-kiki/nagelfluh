//! Highlighting and completion of what is being typed, from the language server's `Document`
//! over the session's file, the input read as written after it. Runs on a thread of its own and
//! answers only the newest request after a pause in typing, so typing never waits. Knows the
//! language server's document; nothing of a terminal.

use std::{
    ops::Range,
    path::PathBuf,
    sync::mpsc::{Receiver, RecvTimeoutError},
    time::Duration,
};

use crate::language::{Completion, Document, TokenKind};

/// How long typing must pause before the input is read again.
const PAUSE: Duration = Duration::from_millis(80);

/// What is being typed and where, after which statements, in which file's directory.
#[derive(Clone, Debug)]
pub struct Asking {
    /// Counts the edits, so that an answer to an older input is known.
    pub version: u64,
    pub statements: String,
    pub input: String,
    pub cursor: usize,
    pub loaded: Option<PathBuf>,
    /// Whether completions are asked for, not only highlights.
    pub completing: bool,
}

/// The highlights of the input, by byte span in it, and the completions asked for.
#[derive(Clone, Debug, Default)]
pub struct Assisted {
    pub version: u64,
    pub highlights: Vec<(Range<usize>, TokenKind)>,
    pub completions: Option<Vec<Completion>>,
}

/// Answers the newest of `asked` after each pause, through `answer`, until `asked` closes.
pub fn assist(asked: Receiver<Asking>, answer: impl Fn(Assisted)) {
    while let Ok(mut newest) = asked.recv() {
        loop {
            match asked.recv_timeout(PAUSE) {
                Ok(newer) => newest = newer,
                Err(RecvTimeoutError::Timeout) => break,
                Err(RecvTimeoutError::Disconnected) => return,
            }
        }
        answer(assisted(&newest));
    }
}

/// The input as it is written after the session's file: highlighted with the names the file
/// has, completed with what is in scope at its end.
fn assisted(asking: &Asking) -> Assisted {
    let document = match &asking.loaded {
        Some(path) => Document::for_uri(&format!("file://{}", path.display()), &asking.statements),
        None => Document::new(&asking.statements),
    };
    let highlights = document.tokens_of(&asking.input).into_iter();
    let completions = asking
        .completing
        .then(|| document.completions_in(&asking.input, asking.cursor));
    Assisted {
        version: asking.version,
        highlights: highlights.map(|h| (h.span, h.kind)).collect(),
        completions,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn asking(input: &str, completing: bool) -> Asking {
        Asking {
            version: 1,
            statements: "def area :: Any = #four;\n".into(),
            input: input.into(),
            cursor: input.len(),
            loaded: None,
            completing,
        }
    }

    #[test]
    fn the_input_is_highlighted_with_the_session_s_names() {
        let assisted = assisted(&asking("(area, #a@1)", false));
        let kinds: Vec<(Range<usize>, TokenKind)> = assisted.highlights;
        assert!(kinds.contains(&(1..5, TokenKind::Definition)), "{kinds:?}");
        assert!(kinds.contains(&(10..11, TokenKind::Number)), "{kinds:?}");
    }

    #[test]
    fn a_module_s_members_are_completed() {
        let completions = assisted(&asking("std.pre", true)).completions.unwrap();
        assert!(completions.iter().any(|c| c.label == "prelude"));
    }
}
