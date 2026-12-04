//! nagelfluh at a prompt: each line is a term, printed with its findings; `:t term` prints its
//! checked type; `name = term;` defines a name for later lines. Givens are unknowns.

use std::error::Error;

use nagelfluh::{
    kernel::{Identities, Term},
    parse::{
        Environment, Line, Parsed, Supply, core_environment, evaluate_parsed, parse_line,
        parse_term, print, render_errors, render_findings,
    },
};
use rustyline::{DefaultEditor, error::ReadlineError};

const HISTORY_FILE: &str = ".nagelfluh_history";
const TYPE_COMMAND: &str = ":t ";

fn main() -> Result<(), Box<dyn Error>> {
    let mut editor = DefaultEditor::new()?;
    let _ = editor.load_history(HISTORY_FILE);
    let mut environment = core_environment();
    let mut identities = Identities::new();
    loop {
        match editor.readline("> ") {
            Ok(line) => {
                editor.add_history_entry(line.as_str())?;
                answer(&line, &mut environment, &mut identities);
            }
            Err(ReadlineError::Interrupted) => continue,
            Err(ReadlineError::Eof) => break,
            Err(e) => return Err(e.into()),
        }
    }
    let _ = editor.save_history(HISTORY_FILE);
    Ok(())
}

fn answer(line: &str, environment: &mut Environment, identities: &mut Identities) {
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
            show(line, &parsed, Supply::Unknowns(identities));
        }
        Ok(Line::Definition { name, value }) => {
            if let Some(value) = show(line, &value, Supply::Unknowns(identities)) {
                environment.insert(name, value);
            }
        }
        Err(errors) => eprint!("{}", render_errors(line, &errors)),
    }
}

/// Runs `parsed`, prints its value and findings, and returns the value.
fn show(source: &str, parsed: &Parsed, supply: Supply) -> Option<Term> {
    match evaluate_parsed(parsed, supply) {
        Ok(ran) => {
            if let Some(value) = &ran.value {
                println!("{}", print(value));
            }
            eprint!("{}", render_findings(source, parsed, &ran.findings));
            ran.value
        }
        Err(error) => {
            eprintln!("{error}");
            None
        }
    }
}
