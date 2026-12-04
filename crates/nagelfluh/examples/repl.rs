//! nagelfluh: reads a term, checks it, prints its normal form and its type.

use std::error::Error;

use nagelfluh::{kernel::Checker, parse};
use rustyline::{DefaultEditor, error::ReadlineError};

const HISTORY_FILE: &str = ".nagelfluh_history";

fn main() -> Result<(), Box<dyn Error>> {
    let mut rl = DefaultEditor::new()?;
    let _ = rl.load_history(HISTORY_FILE);

    println!("nagelfluh repl v1.0");

    loop {
        match rl.readline("> ") {
            Ok(line) => {
                rl.add_history_entry(line.as_str())?;

                match parse::parse(&line) {
                    Ok(Some(term)) => match Checker::new().infer(&term) {
                        Ok(ty) => println!("{} : {}", term.reduce(), Checker::new().show(&ty)),
                        Err(error) => eprintln!("{error}"),
                    },
                    Ok(None) => {}

                    Err(report) => eprint!("{report}"),
                }
            }
            Err(ReadlineError::Interrupted) => continue,
            Err(ReadlineError::Eof) => break,
            Err(e) => return Err(e.into()),
        }
    }

    let _ = rl.save_history(HISTORY_FILE);
    Ok(())
}
