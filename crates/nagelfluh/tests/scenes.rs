//! Every scene under `scenes/` compiles against a synthetic track that offers the features viz
//! offers. The scenes are the owner's to change; this only checks that they still compile.

use std::path::Path;

use nagelfluh::scene::{Track, compile};

/// The features viz offers for a track (`crates/app/README.md`), and `bass` for older scenes.
fn track() -> Track {
    let mut features: Vec<String> = [
        "rms",
        "flux",
        "onset_strength",
        "centroid",
        "beat_phase",
        "bar_phase",
        "bass",
    ]
    .map(String::from)
    .to_vec();
    features.extend((0..64).map(|i| format!("mel_{i}")));
    features.extend((0..12).map(|i| format!("chroma_{i}")));
    Track {
        features,
        duration_seconds: 10.0,
    }
}

#[test]
fn every_scene_compiles() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("scenes");
    let mut failures = Vec::new();
    for entry in std::fs::read_dir(&directory).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_none_or(|e| e != "nf") {
            continue;
        }
        let source = std::fs::read_to_string(&path).unwrap();
        if let Err(error) = compile(&source, &track()) {
            failures.push(format!("{}\n{}", path.display(), error.render(&source)));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
