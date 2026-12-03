//! Compiles a `.nf` scene and prints its WGSL to stdout, and the size of the residual program
//! and the time each step took to stderr. Features named on the command line after the file.
//!
//! cargo run --release --example emit -- scenes/mandelbulb.nf bass

use std::{error::Error, time::Instant};

use nagelfluh::{
    environment::Environment,
    parse::parse_in,
    residual::lower_scene,
    scene::{CompileError, Track},
    wgsl::emit,
};

fn main() -> Result<(), Box<dyn Error>> {
    let mut arguments = std::env::args().skip(1);
    let path = arguments
        .next()
        .ok_or("usage: emit <scene.nf> [feature ...]")?;
    let track = Track {
        features: arguments.collect(),
        duration_seconds: 0.0,
    };
    let source = std::fs::read_to_string(&path)?;

    let start = Instant::now();
    let environment = Environment::new(&track.features);
    let term = parse_in(&source, &environment).map_err(CompileError::Syntax);
    let term = term
        .and_then(|t| t.ok_or(CompileError::Empty))
        .map_err(|e| e.render(&source))?;
    let parsed = Instant::now();
    let residual = lower_scene(&term).map_err(|e| CompileError::from(e).render(&source))?;
    let lowered = Instant::now();
    let shader = emit(&residual, "distance_to_scene", "Scene")?;
    let emitted = Instant::now();

    print!("{}", shader.text);
    let [constant, track_stage, frame, pixel] = residual.program.census();
    let signal_nodes: usize = residual.signals.iter().map(|s| s.program.nodes.len()).sum();
    let ms = |a: Instant, b: Instant| (b - a).as_secs_f64() * 1e3;
    eprintln!(
        "nodes {} (constant {constant}, track {track_stage}, frame {frame}, pixel {pixel})",
        residual.program.nodes.len()
    );
    eprintln!(
        "signal nodes {signal_nodes} in {} signals",
        residual.signals.len()
    );
    eprintln!("uniforms {}", shader.uniforms.len());
    eprintln!(
        "wgsl {} bytes, {} lines",
        shader.text.len(),
        shader.text.lines().count()
    );
    eprintln!("parse {:.2} ms", ms(start, parsed));
    eprintln!("reduce and lower {:.2} ms", ms(parsed, lowered));
    eprintln!("emit {:.2} ms", ms(lowered, emitted));
    Ok(())
}
