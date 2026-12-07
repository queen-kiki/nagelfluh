//! Highlighting and completion of what is being typed, from the language server's `Document`
//! over the session's statements with the input after them. Runs on a thread of its own and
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

/// The input as the `provide` of the statements, or, when it is a statement, after them.
fn assisted(asking: &Asking) -> Assisted {
    let statement = asking.input.trim_end().ends_with(';');
    let head = match statement {
        true => asking.statements.clone(),
        false => format!("{}provide ", asking.statements),
    };
    let tail = if statement { "\nprovide ();" } else { "" };
    let text = format!("{head}{}{tail}", asking.input);
    let document = match &asking.loaded {
        Some(path) => Document::for_uri(&format!("file://{}", path.display()), &text),
        None => Document::new(&text),
    };
    let start = head.len();
    let end = start + asking.input.len();
    let highlights = document.tokens().into_iter().filter_map(|highlight| {
        let inside = highlight.span.start >= start && highlight.span.end <= end;
        inside.then(|| {
            (
                highlight.span.start - start..highlight.span.end - start,
                highlight.kind,
            )
        })
    });
    let completions = asking
        .completing
        .then(|| document.completions(start + asking.cursor));
    Assisted {
        version: asking.version,
        highlights: highlights.collect(),
        completions,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn asking(input: &str, completing: bool) -> Asking {
        Asking {
            version: 1,
            statements: "use math;\narea = 4;\n".into(),
            input: input.into(),
            cursor: input.len(),
            loaded: None,
            completing,
        }
    }

    #[test]
    fn the_input_is_highlighted_with_the_session_s_names() {
        let assisted = assisted(&asking("area + 1", false));
        let kinds: Vec<(Range<usize>, TokenKind)> = assisted.highlights;
        assert!(kinds.contains(&(0..4, TokenKind::Definition)), "{kinds:?}");
        assert!(kinds.contains(&(7..8, TokenKind::Number)), "{kinds:?}");
    }

    #[test]
    fn a_module_s_members_are_completed() {
        let completions = assisted(&asking("math.sq", true)).completions.unwrap();
        assert!(completions.iter().any(|c| c.label == "sqrt"));
    }
}
