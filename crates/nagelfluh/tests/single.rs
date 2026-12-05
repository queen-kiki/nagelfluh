//! One number on the CPU and on the GPU: a frame-stage node of the residual program, computed on
//! the CPU, is bit for bit the value of the same expression computed with Rust's f32 functions,
//! as the shader computes it in f32. Constants folded into the program are f32 too.

use nagelfluh::{
    eval::{Inputs, result},
    host::Host,
    modules::scene,
    residual::Stage,
    scene::{compile, sources_of},
};

/// The times the expressions are evaluated at.
const TIMES: [f32; 4] = [0.0, 0.37, 1.9, 61.25];

/// An expression of `in.t`, and the same expression in Rust's f32.
type Case = (&'static str, fn(f32) -> f32);

const CASES: [Case; 10] = [
    ("math.sin (in.t * 1.3) + 0.1", |t| (t * 1.3).sin() + 0.1),
    ("math.cos (0.7 * in.t) * 0.31", |t| (0.7 * t).cos() * 0.31),
    ("math.sqrt (in.t + 0.2) / 3.0", |t| (t + 0.2).sqrt() / 3.0),
    ("math.exp (0.1 * in.t) - 1.0", |t| (0.1 * t).exp() - 1.0),
    ("math.log (in.t + 1.1)", |t| (t + 1.1).ln()),
    ("math.pow (in.t + 0.5) 1.7", |t| (t + 0.5).powf(1.7)),
    ("math.atan2 (in.t - 1.0) 0.3", |t| (t - 1.0).atan2(0.3)),
    // A constant folded before it meets the frame-stage input.
    ("math.sin 0.7 * 1.3 + in.t", |t| 0.7_f32.sin() * 1.3 + t),
    ("math.length (in.t, 0.25 * in.t, 0.1)", |t| {
        (t * t + (0.25 * t) * (0.25 * t) + 0.1 * 0.1).sqrt()
    }),
    ("math.clamp ((in.t * 0.9 + 70.0) / 40.0) 0.0 1.0", |t| {
        ((t * 0.9 + 70.0) / 40.0).clamp(0.0, 1.0)
    }),
];

#[test]
fn a_frame_stage_node_is_its_f32_value_bit_for_bit() {
    let host = Host::new().with_std();
    for (expression, want) in CASES {
        let source =
            format!("use math;\nin = given (p: (Num, Num, Num), t: Num);\nprovide {expression}");
        let compiled = compile(&source, &sources_of(&scene::module()), &host)
            .unwrap_or_else(|e| panic!("{}", e.render(&source)));
        let program = &compiled.residual.program;
        assert_eq!(
            program.nodes[program.result].stage,
            Stage::Frame,
            "{expression}"
        );
        for time in TIMES {
            let givens = scene::givens([0.0; 3], time);
            let got = result(program, &Inputs::givens(&givens))[0];
            let want = want(time);
            assert_eq!(
                got.to_bits(),
                want.to_bits(),
                "{expression} at {time}: {got} want {want}"
            );
        }
    }
}
