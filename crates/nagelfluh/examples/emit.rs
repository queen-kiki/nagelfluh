//! Compiles a `.nf` scene with the standard inputs (the module `scene`: a position per pixel, a
//! time per frame) and prints its WGSL to stdout, and the size of the residual program and the
//! time each step took to stderr.
//!
//! The arguments after the file name are the features of the track the scene may read.
//!
//! cargo run -p nagelfluh --example emit -- scenes/pulse.nf rms

use std::{error::Error, time::Instant};

use nagelfluh::{
    modules::scene,
    scene::{compile, sources_of},
    wgsl::emit,
};

fn main() -> Result<(), Box<dyn Error>> {
    let path = std::env::args()
        .nth(1)
        .ok_or("usage: emit <scene.nf> <feature>...")?;
    let features: Vec<String> = std::env::args().skip(2).collect();
    let source = std::fs::read_to_string(&path)?;

    let start = Instant::now();
    let compiled = compile(&source, &sources_of(&scene::module()), &features)
        .map_err(|e| e.render(&source))?;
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
