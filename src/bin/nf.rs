//! `nf` is nagelfluh at a prompt (`nagelfluh::repl`), `nf -i file.nf` the prompt inside a file.
//! `nf file.nf` checks the file, serving the modules beside it and the standard library, and
//! runs it when the check finds nothing: it prints what the file provides, or for a file with
//! givens the type of that. `nf fmt file.nf ...` formats the files in place. A file that does
//! not parse or does not check ends the command with an error.

use std::{error::Error, path::Path, process::ExitCode};

use nagelfluh::{
    host::Host,
    parse::{
        Parsed, Ran, Supply, core_environment, evaluate_parsed, evaluate_seen, format_file,
        parse_file, print_type_with, print_with, render_errors, render_findings_with,
    },
    repl,
};
use nagelfluh_core::{run::Seen, value::Value};

/// The option that opens the prompt inside a file.
const INSIDE: &str = "-i";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let done = match arguments.split_first() {
        Some((command, paths)) if command == FORMAT_COMMAND => format_files(paths),
        Some((option, [path])) if option == INSIDE => prompt(Some(path.into())),
        Some((path, _)) => run_file(Path::new(path)),
        None => prompt(None),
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
    let Some(seen) = checked(&source, &parsed) else {
        return Err(format!("{} does not check", path.display()).into());
    };
    let supply = if parsed.givens.is_empty() {
        Supply::Values(&[])
    } else {
        Supply::Types
    };
    show(&source, &parsed, supply, &seen);
    Ok(())
}

/// The type at each place, when the check of `parsed` finds nothing; what it finds is
/// printed, its types written with the names in scope where it is.
fn checked(source: &str, parsed: &Parsed) -> Option<Seen> {
    match evaluate_seen(parsed, Supply::Types) {
        Ok((outcome, seen)) => {
            let found = &outcome.findings;
            let findings = render_findings_with(source, parsed, found, Ran::OnTypes, Some(&seen));
            eprint!("{findings}");
            outcome.findings.is_empty().then_some(seen)
        }
        Err(error) => {
            eprintln!("{error}");
            None
        }
    }
}

fn prompt(file: Option<std::path::PathBuf>) -> Result<(), Box<dyn Error>> {
    Ok(repl::run(file)?)
}

/// Runs `parsed`, prints its value, a type as people read one, and its findings, written with
/// the names in scope as `seen`, the places of its check, says they are; returns the value.
fn show(source: &str, parsed: &Parsed, supply: Supply, seen: &Seen) -> Option<Value> {
    let ran = match supply {
        Supply::Types => Ran::OnTypes,
        Supply::Values(_) => Ran::OnValues,
    };
    match evaluate_parsed(parsed, supply) {
        Ok(outcome) => {
            let names = parsed.result_names(seen);
            let printed = match ran {
                Ran::OnTypes => print_type_with(&outcome.value, &names),
                Ran::OnValues => print_with(&outcome.value, &names),
            };
            println!("{printed}");
            eprint!(
                "{}",
                render_findings_with(source, parsed, &outcome.findings, ran, Some(seen))
            );
            Some(outcome.value)
        }
        Err(error) => {
            eprintln!("{error}");
            None
        }
    }
}
