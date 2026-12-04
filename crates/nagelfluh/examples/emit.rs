//! Compiles a `.nf` scene with the standard inputs (the module `scene`: a position per pixel, a
//! time per frame) and prints its WGSL to stdout, and the size of the residual program and the
//! time each step took to stderr.
//!
//! The modules it may use are `track`, with the features named after the file name, `data`,
//! `audio`, and the files in `modules/`. An input `sound` is a whole-track value bound at the
//! track stage; emitting computes no whole-track value, so no sound is read.
//!
//! cargo run -p nagelfluh --example emit -- crates/nagelfluh/scenes/pulse.nf rms

use std::{error::Error, time::Instant};

use nagelfluh::{
    host::Host,
    modules::{scene, track},
    residual::Stage,
    scene::{Source, compile, sources_of},
    wgsl::emit,
};

fn main() -> Result<(), Box<dyn Error>> {
    let path = std::env::args()
        .nth(1)
        .ok_or("usage: emit <scene.nf> <feature>...")?;
    let features: Vec<String> = std::env::args().skip(2).collect();
    let features: Vec<&str> = features.iter().map(String::as_str).collect();
    let source = std::fs::read_to_string(&path)?;
    let host = Host::new()
        .with_native(track::module(&features))
        .with_native(viz_data::module::module())
        .with_native(viz_audio::module::module())
        .with_directory(concat!(env!("CARGO_MANIFEST_DIR"), "/modules"));

    let start = Instant::now();
    let mut sources = sources_of(&scene::module());
    sources.push(Source {
        label: "sound".into(),
        name: "sound".into(),
        width: 1,
        stage: Stage::Track,
    });
    let compiled = compile(&source, &sources, &host).map_err(|e| e.render(&source))?;
    let compiled_at = Instant::now();
    let shader = emit(&compiled.residual, "distance_to_scene", "Scene")?;
    let emitted = Instant::now();

    print!("{}", shader.text);
    let program = &compiled.residual.program;
    let [constant, track, frame, pixel] = program.census();
    let ms = |a: Instant, b: Instant| (b - a).as_secs_f64() * 1e3;
    eprintln!(
        "nodes {} (constant {constant}, track {track}, frame {frame}, pixel {pixel})",
        program.nodes.len()
    );
    eprintln!("uniforms {}", shader.uniforms.len());
    eprintln!("signals {}", compiled.residual.signals.len());
    eprintln!("knobs {}", compiled.residual.knobs.len());
    eprintln!("findings {}", compiled.findings.len());
    eprintln!("compile {:.2} ms", ms(start, compiled_at));
    eprintln!("emit {:.2} ms", ms(compiled_at, emitted));
    Ok(())
}
