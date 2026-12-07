//! What a line typed at the prompt asks for: a command, written `:name argument`, or a line for
//! the session. The commands are a closed set, each with its words for `:help`. Knows text.

use std::path::PathBuf;

/// See the module comment.
#[derive(Clone, Debug, PartialEq)]
pub enum Command {
    /// A term or a statement, for the session.
    Line(String),
    Type(String),
    /// The type spelled out, without the names in scope.
    TypeSpelled(String),
    Load(PathBuf),
    Reload,
    Remove(String),
    Browse,
    Show,
    Save(PathBuf),
    Check,
    Run,
    Errors,
    Stale,
    Help,
    Quit,
    /// A command that is not one, or lacks its argument.
    Unknown(String),
}

/// The commands as `:help` lists them: how each is written and what it does.
pub const HELP: &[(&str, &str)] = &[
    (":t term", "type of a term, not run"),
    (":t! term", "the type spelled out"),
    (":load file", "load a file; its definitions are in scope"),
    (":reload", "read the files again"),
    (":rm name", "remove the lines typed here that define a name"),
    (":browse", "names in scope with their types"),
    (":show", "the session as a file"),
    (":save file", "write the session as a file"),
    (":check", "what nf check prints of the session"),
    (":run", "what nf run prints of the session"),
    (":errors", "errors of the loaded file"),
    (":stale", "definitions that no longer check"),
    (":help", "this list"),
    (":quit", "leave; also Ctrl-D"),
];

/// The command `line` is.
pub fn command(line: &str) -> Command {
    let trimmed = line.trim();
    let Some(written) = trimmed.strip_prefix(':') else {
        return Command::Line(line.to_owned());
    };
    let (name, argument) = written
        .split_once(char::is_whitespace)
        .map_or((written, ""), |(name, rest)| (name, rest.trim()));
    match (name, argument.is_empty()) {
        ("t" | "type", false) => Command::Type(argument.to_owned()),
        ("t!", false) => Command::TypeSpelled(argument.to_owned()),
        ("load" | "l", false) => Command::Load(PathBuf::from(argument)),
        ("reload" | "r", true) => Command::Reload,
        ("rm", false) => Command::Remove(argument.to_owned()),
        ("browse" | "b", true) => Command::Browse,
        ("show", true) => Command::Show,
        ("save", false) => Command::Save(PathBuf::from(argument)),
        ("check", true) => Command::Check,
        ("run", true) => Command::Run,
        ("errors", true) => Command::Errors,
        ("stale", true) => Command::Stale,
        ("help" | "h" | "?", true) => Command::Help,
        ("quit" | "q", true) => Command::Quit,
        _ => Command::Unknown(trimmed.to_owned()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_command_is_read_with_its_argument() {
        assert_eq!(command(":t f #b"), Command::Type("f #b".into()));
        assert_eq!(command(":t! x"), Command::TypeSpelled("x".into()));
        assert_eq!(command(":load a.nf"), Command::Load("a.nf".into()));
        assert_eq!(command("f #b"), Command::Line("f #b".into()));
        assert_eq!(command(":t"), Command::Unknown(":t".into()));
    }
}
