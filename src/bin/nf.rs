//! nagelfluh at a prompt: each line is a term, printed with its findings; `:t term` prints its
//! checked type; `name = term;` defines a name for later lines. `nf file.nf` runs the file
//! instead, serving the modules beside it and the standard library, and prints what it provides.
//! `nf fmt file.nf ...` formats the files in place.

use std::{error::Error, path::Path};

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

fn main() -> Result<(), Box<dyn Error>> {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match arguments.split_first() {
        Some((command, paths)) if command == FORMAT_COMMAND => format_files(paths),
        Some((path, _)) => run_file(Path::new(path)),
        None => prompt(),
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

/// Runs the file at `path` and prints what it provides.
fn run_file(path: &Path) -> Result<(), Box<dyn Error>> {
    let source = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let host = Host::new().with_std();
    host.serve_beside(path);
    match parse_file(&source, &core_environment(), &host) {
        Ok(parsed) => {
            show(&source, &parsed, Supply::Values(&[]));
        }
        Err(errors) => eprint!("{}", render_errors(&source, &errors)),
    }
    Ok(())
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
            show(line, &parsed, Supply::Values(&[]));
        }
        Ok(Line::Definition { name, value }) => {
            if let Some(value) = show(line, &value, Supply::Values(&[])) {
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
