//! Every test and example file of the crate is a target of its manifest: with `autotests` and
//! `autoexamples` off, a file not listed would never be compiled.

/// The files directly in `directory` with the extension `rs`, relative to the crate; none when
/// there is no such directory.
fn rust_files(directory: &str) -> Vec<String> {
    let path = format!("{}/{directory}", env!("CARGO_MANIFEST_DIR"));
    let Ok(entries) = std::fs::read_dir(path) else {
        return Vec::new();
    };
    let mut files: Vec<String> = entries
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|e| e == "rs"))
        .map(|path| {
            format!(
                "{directory}/{}",
                path.file_name().unwrap().to_str().unwrap()
            )
        })
        .collect();
    files.sort();
    files
}

#[test]
fn every_test_and_example_is_a_target() {
    let manifest = include_str!("../Cargo.toml");
    for file in rust_files("tests")
        .into_iter()
        .chain(rust_files("examples"))
    {
        let listed = format!("path = \"{file}\"");
        assert!(
            manifest.contains(&listed),
            "{file} is not a target in Cargo.toml"
        );
    }
}
