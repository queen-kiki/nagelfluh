//! `nf-lsp`: the nagelfluh language server, over standard input and output. What it answers is
//! the library's (`language::server`).

use std::process::ExitCode;

use lsp_server::Connection;
use nagelfluh::language::server::serve;

fn main() -> ExitCode {
    let (connection, io_threads) = Connection::stdio();
    let served = serve(&connection);
    // The writer thread ends once every sender is gone.
    drop(connection);
    let joined = io_threads.join();
    match (served, joined) {
        (Ok(()), Ok(())) => ExitCode::SUCCESS,
        (Err(why), _) => {
            eprintln!("{why}");
            ExitCode::FAILURE
        }
        (_, Err(why)) => {
            eprintln!("{why}");
            ExitCode::FAILURE
        }
    }
}
