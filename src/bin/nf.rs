//! nagelfluh at a prompt: each line is a term, checked and then run, printed with its findings;
//! `:t term` prints its checked type; `name = term;` defines a name for later lines.
//! `nf file.nf` checks the file, serving the modules beside it and the standard library, and
//! runs it when the check finds nothing: it prints what the file provides, or for a file with
//! givens the type of that. `nf fmt file.nf ...` formats the files in place. A file that does
//! not parse or does not check ends the command with an error.

use std::{error::Error, path::Path, process::ExitCode};

use nagelfluh::{
    host::Host,
    parse::{
        Environment, Line, Parsed, Ran, Supply, core_environment, evaluate_parsed, format_file,
        parse_file, parse_line, parse_term, print, print_type, render_errors, render_findings,
    },
};
use nagelfluh_core::value::Value;
use rustyline::{DefaultEditor, error::ReadlineError};

const HISTORY_FILE: &str = ".nagelfluh_history";
const TYPE_COMMAND: &str = ":t ";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let done = match arguments.split_first() {
        Some((command, paths)) if command == FORMAT_COMMAND => format_files(paths),
        Some((path, _)) => run_file(Path::new(path)),
        None => prompt(),
    };
    match done {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

const FORMAT_COMMAND: &str = "fmt";

/// Formats each file at `paths` in place; one that does not parse is left as it is, its errors
/// printed.
fn format_files(paths: &[String]) -> Result<(), Box<dyn Error>> {
    let mut failed = 0;
    for path in paths {
        let source =
            std::fs::read_to_string(path).map_err(|e| format!("cannot read {path}: {e}"))?;
        match format_file(&source) {
            Ok(formatted) if formatted == source => {}
            Ok(formatted) => std::fs::write(path, formatted)?,
            Err(errors) => {
                eprintln!("{path}:");
                eprint!("{}", render_errors(&source, &errors));
                failed += 1;
            }
        }
    }
    match failed {
        0 => Ok(()),
        n => Err(format!("{n} file(s) not formatted").into()),
    }
}

/// Checks the file at `path`, and runs it when the check finds nothing: prints what it
/// provides, or its type when it has givens, which a run would need values for.
fn run_file(path: &Path) -> Result<(), Box<dyn Error>> {
    let source = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let host = Host::new().with_std();
    host.serve_beside(path);
    let parsed = match parse_file(&source, &core_environment(), &host) {
        Ok(parsed) => parsed,
        Err(errors) => {
            eprint!("{}", render_errors(&source, &errors));
            return Err(format!("{} does not parse", path.display()).into());
        }
    };
    if !checks(&source, &parsed) {
        return Err(format!("{} does not check", path.display()).into());
    }
    let supply = if parsed.givens.is_empty() {
        Supply::Values(&[])
    } else {
        Supply::Types
    };
    show(&source, &parsed, supply);
    Ok(())
}

/// Whether the check of `parsed` finds nothing; what it finds is printed.
fn checks(source: &str, parsed: &Parsed) -> bool {
    match evaluate_parsed(parsed, Supply::Types) {
        Ok(outcome) => {
            let findings = render_findings(source, parsed, &outcome.findings, Ran::OnTypes);
            eprint!("{findings}");
            outcome.findings.is_empty()
        }
        Err(error) => {
            eprintln!("{error}");
            false
        }
    }
}

fn prompt() -> Result<(), Box<dyn Error>> {
    let mut editor = DefaultEditor::new()?;
    let _ = editor.load_history(HISTORY_FILE);
    let mut environment = core_environment();
    loop {
        match editor.readline("> ") {
            Ok(line) => {
                editor.add_history_entry(line.as_str())?;
                answer(&line, &mut environment);
            }
            Err(ReadlineError::Interrupted) => continue,
            Err(ReadlineError::Eof) => break,
            Err(e) => return Err(e.into()),
        }
    }
    let _ = editor.save_history(HISTORY_FILE);
    Ok(())
}

fn answer(line: &str, environment: &mut Environment) {
    if line.trim().is_empty() {
        return;
    }
    if let Some(source) = line.strip_prefix(TYPE_COMMAND) {
        match parse_term(source, environment) {
            Ok(parsed) => {
                show(source, &parsed, Supply::Types);
            }
            Err(errors) => eprint!("{}", render_errors(source, &errors)),
        }
        return;
    }
    match parse_line(line, environment) {
        Ok(Line::Term(parsed)) => {
            if checks(line, &parsed) {
                show(line, &parsed, Supply::Values(&[]));
            }
        }
        Ok(Line::Definition { name, value }) => {
            if checks(line, &value)
                && let Some(value) = show(line, &value, Supply::Values(&[]))
            {
                environment.insert(name, value);
            }
        }
        Err(errors) => eprint!("{}", render_errors(line, &errors)),
    }
}

/// Runs `parsed`, prints its value, a type as people read one, and its findings, and returns
/// the value.
fn show(source: &str, parsed: &Parsed, supply: Supply) -> Option<Value> {
    let ran = match supply {
        Supply::Types => Ran::OnTypes,
        Supply::Values(_) => Ran::OnValues,
    };
    match evaluate_parsed(parsed, supply) {
        Ok(outcome) => {
            let printed = match ran {
                Ran::OnTypes => print_type(&outcome.value),
                Ran::OnValues => print(&outcome.value),
            };
            println!("{printed}");
            eprint!(
                "{}",
                render_findings(source, parsed, &outcome.findings, ran)
            );
            Some(outcome.value)
        }
        Err(error) => {
            eprintln!("{error}");
            None
        }
    }
}
