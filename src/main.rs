//! nagelfluh

use std::error::Error;

use nagelfluh::parse;
use rustyline::{DefaultEditor, error::ReadlineError};

const HISTORY_FILE: &str = ".nagelfluh_history";

fn main() -> Result<(), Box<dyn Error>> {
    let mut rl = DefaultEditor::new()?;
    let _ = rl.load_history(HISTORY_FILE);

    println!("nagelfluh repl v1.0");

    loop {
        match rl.readline("> ") {
            Ok(line) => {
                if line.trim().is_empty() {
                    continue;
                }
                rl.add_history_entry(line.as_str())?;

                match parse::parse(&line) {
                    Ok(term) => println!("{}", term.reduce()),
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
