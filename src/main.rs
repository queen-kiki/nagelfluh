//! nagelfluh

mod kernel;
mod parse;

fn main() {
    let src = std::env::args().nth(1).unwrap_or("(x => x x) a".into());
    match parse::parse(&src) {
        Ok(term) => println!("{}", term.reduce()),
        Err(report) => eprint!("{report}"),
    }
}
