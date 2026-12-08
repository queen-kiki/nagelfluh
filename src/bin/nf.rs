//! `nf` is nagelfluh at a prompt (`nagelfluh::repl`), `nf -i file.nf` the prompt inside a file.
//! `nf check file.nf` checks the file, serving the modules beside it and the standard library,
//! and prints its givens and its definitions, each with its type. `nf run file.nf`, or
//! `nf file.nf`, checks it and runs it when the check finds nothing: it prints the file's
//! `main`; `nf run --check-native file.nf` also fails where a native function does not keep its
//! `native def`. `nf fmt file.nf ...` formats the files in place. A file that does not parse or does
//! not check ends the command with an error, and so does running a file with givens, which no
//! values can be supplied for yet.

use std::{error::Error, path::Path, process::ExitCode};

use nagelfluh::{
    host::Host,
    parse::{
        MAIN, Parsed, Ran, Severity, Supply, core_environment, evaluate_parsed, evaluate_seen,
        format_file, listing, main_of, parse_file, print_with, render_errors, render_findings_with,
        render_warnings, severity, warnings,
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
        Some((command, [path])) if command == CHECK_COMMAND => check_file(Path::new(path)),
        Some((command, [path])) if command == RUN_COMMAND => run_file(Path::new(path), false),
        Some((command, [option, path])) if command == RUN_COMMAND && option == CHECK_NATIVE => {
            run_file(Path::new(path), true)
        }
        Some((option, [path])) if option == INSIDE => prompt(Some(path.into())),
        Some((path, _)) => run_file(Path::new(path), false),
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
const CHECK_COMMAND: &str = "check";
const RUN_COMMAND: &str = "run";
/// The option of `run` that checks native functions against their declarations.
const CHECK_NATIVE: &str = "--check-native";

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
                eprint!("{}", render_errors(path, &source, &errors));
                failed += 1;
            }
        }
    }
    match failed {
        0 => Ok(()),
        n => Err(format!("{n} file(s) not formatted").into()),
    }
}

/// The file at `path` parsed, with the host serving the modules beside it and the standard
/// library, its native functions checked when `checks_natives`; its errors printed when it
/// does not parse.
fn parsed_file(path: &Path, checks_natives: bool) -> Result<(String, Parsed), Box<dyn Error>> {
    let source = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let host = match checks_natives {
        true => Host::new().with_std().checking_natives(),
        false => Host::new().with_std(),
    };
    host.serve_beside(path);
    match parse_file(&source, &core_environment(), &host) {
        Ok(parsed) => Ok((source, parsed)),
        Err(errors) => {
            eprint!("{}", render_errors(&named(path), &source, &errors));
            Err(format!("{} does not parse", path.display()).into())
        }
    }
}

/// Checks the file at `path` and prints its givens, then its definitions, each with its type.
fn check_file(path: &Path) -> Result<(), Box<dyn Error>> {
    let (source, parsed) = parsed_file(path, false)?;
    let Some((checked, seen)) = checked(&named(path), &source, &parsed) else {
        return Err(format!("{} does not check", path.display()).into());
    };
    let names = parsed.result_names(&seen);
    for line in listing(&parsed, &checked, &names) {
        println!("{line}");
    }
    Ok(())
}

/// Checks the file at `path`, and runs it when the check finds nothing: prints its `main`, and
/// says when it has none. A file with givens is not run: no values can be supplied yet.
fn run_file(path: &Path, checks_natives: bool) -> Result<(), Box<dyn Error>> {
    let (source, parsed) = parsed_file(path, checks_natives)?;
    let Some((_, seen)) = checked(&named(path), &source, &parsed) else {
        return Err(format!("{} does not check", path.display()).into());
    };
    if let Some(given) = parsed.givens.first() {
        let count = parsed.givens.len();
        return Err(format!(
            "{}: {count} argument(s) not supplied, the first {}",
            path.display(),
            given.label
        )
        .into());
    }
    let Some(record) = show(&named(path), &source, &parsed, &seen) else {
        return Err(format!("{} did not run", path.display()).into());
    };
    if main_of(&record).is_none() {
        eprintln!("{}: no {MAIN}", path.display());
    }
    Ok(())
}

/// The type at each place, when the check of `parsed` finds nothing; what it finds is
/// printed, its types written with the names in scope where it is.
fn checked(name: &str, source: &str, parsed: &Parsed) -> Option<(Value, Seen)> {
    match evaluate_seen(parsed, Supply::Types) {
        Ok((outcome, seen)) => {
            let found = &outcome.findings;
            let findings =
                render_findings_with(name, source, parsed, found, Ran::OnTypes, Some(&seen));
            eprint!("{findings}");
            eprint!(
                "{}",
                render_warnings(name, source, &warnings(parsed, &seen))
            );
            let errors = found.iter().any(|f| severity(f.kind) == Severity::Error);
            (!errors).then_some((outcome.value, seen))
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

/// Runs `parsed`, prints its `main` and its findings, written with the names in scope as `seen`,
/// the places of its check, says they are; returns the file's record.
fn show(name: &str, source: &str, parsed: &Parsed, seen: &Seen) -> Option<Value> {
    match evaluate_parsed(parsed, Supply::Values(&[])) {
        Ok(outcome) => {
            let names = parsed.result_names(seen);
            if let Some(main) = main_of(&outcome.value) {
                println!("{}", print_with(&main, &names));
            }
            eprint!(
                "{}",
                render_findings_with(
                    name,
                    source,
                    parsed,
                    &outcome.findings,
                    Ran::OnValues,
                    Some(seen)
                )
            );
            Some(outcome.value)
        }
        Err(error) => {
            eprintln!("{error}");
            None
        }
    }
}

/// The name a file is called by in what is printed of it.
fn named(path: &Path) -> String {
    path.display().to_string()
}
