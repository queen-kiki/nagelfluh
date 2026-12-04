//! Emitted WGSL: valid in a minimal module, shared nodes once, uniforms fed by the frame stage.

use nagelfluh::{
    residual::Residual,
    scene::{Track, compile},
    wgsl::{Shader, emit},
};

const TOLERANCE: f32 = 1e-5;

fn track() -> Track {
    Track {
        features: vec!["bass".into()],
        duration_seconds: 2.0,
    }
}

fn features(_: &str, time: f32) -> f32 {
    0.5 + time
}

fn scene(src: &str) -> Residual {
    compile(src, &track()).unwrap_or_else(|e| panic!("{}", e.render(src)))
}

/// Parses and validates the shader inside a fragment entry point that calls it.
fn validate(shader: &Shader) {
    let module = format!(
        "{}
@group(0) @binding(0) var<uniform> scene_uniforms: Scene;

@fragment
fn main(@builtin(position) position: vec4<f32>) -> @location(0) vec4<f32> {{
    return vec4<f32>(distance_to_scene(position.xyz, scene_uniforms));
}}
",
        shader.text
    );
    let parsed = naga::front::wgsl::parse_str(&module)
        .unwrap_or_else(|e| panic!("{}\n{module}", e.emit_to_string(&module)));
    naga::valid::Validator::new(
        naga::valid::ValidationFlags::all(),
        naga::valid::Capabilities::all(),
    )
    .validate(&parsed)
    .unwrap_or_else(|e| panic!("{}\n{module}", e.emit_to_string(&module)));
}

fn shader(src: &str) -> Shader {
    emit(&scene(src), "distance_to_scene", "Scene").unwrap()
}

const SCENES: [&str; 5] = [
    "length p - 1.0",
    "b = (1.0, 0.5, 0.25); q = abs p - b; length (max q 0.0) + min (max q.0 (max q.1 q.2)) 0.0",
    "length p - (1.0 + 0.2 * sin t + 0.1 * smooth 0.1 bass t)",
    "n = normalize p; dot n (0.0, 1.0, 0.0) + (max (n * 2.0) 0.5).1",
    "(iterate (count (3.0 + bass t)) (z => abs z * 1.5 - (0.5, 0.5, 0.5)) p).0",
];

#[test]
fn scenes_validate() {
    for src in SCENES {
        validate(&shader(src));
    }
}

#[test]
fn a_constant_scene_validates() {
    let shader = shader("1.0 + 2.0");
    assert!(shader.uniforms.is_empty());
    validate(&shader);
}

#[test]
fn shared_nodes_are_emitted_once() {
    let text = shader(SCENES[1]).text;
    assert_eq!(text.matches("abs(p.x)").count(), 1, "{text}");
    let text = shader("a = length p; a * a + a").text;
    assert_eq!(text.matches("length(").count(), 1, "{text}");
}

#[test]
fn frame_nodes_become_uniforms() {
    let residual = scene(SCENES[2]);
    let shader = emit(&residual, "distance_to_scene", "Scene").unwrap();
    // `1.0 + 0.2 sin t + 0.1 smooth(..)` is one frame-stage value.
    assert_eq!(shader.uniforms.len(), 1, "{}", shader.text);
    assert!(shader.text.contains("u.u0"));
    assert!(!shader.text.contains("sin("));

    let tables = residual.tabulate(&track(), &features).unwrap();
    let time = 1.0;
    let frame = residual.frame(time, &features, &tables);
    let words = shader.pack(&frame);
    let smoothed = tables.read(0, time);
    let want_radius = 1.0 + 0.2 * time.sin() + 0.1 * smoothed;
    assert!((words[0] - want_radius).abs() < TOLERANCE);
    let distance = residual.distance([0.0, 3.0, 4.0], time, &features, &tables);
    assert!((distance - (5.0 - want_radius)).abs() < TOLERANCE);
}

#[test]
fn a_loop_with_a_frame_count_has_a_named_bound() {
    let residual = scene(SCENES[4]);
    let text = emit(&residual, "distance_to_scene", "Scene").unwrap().text;
    assert!(
        text.contains("for (var l0_i = 0; l0_i < l0_count; l0_i++)"),
        "{text}"
    );
    // bass t = 0.5 + t, so at t = 0.6 the count is floor(4.1) = 4.
    let tables = residual.tabulate(&track(), &features).unwrap();
    let mut want = [0.9_f32, -0.3, 0.2];
    for _ in 0..4 {
        want = want.map(|z| z.abs() * 1.5 - 0.5);
    }
    let got = residual.distance([0.9, -0.3, 0.2], 0.6, &features, &tables);
    assert!((got - want[0]).abs() < TOLERANCE, "{got} want {}", want[0]);
}

#[test]
fn uniforms_follow_wgsl_layout() {
    let shader = shader("length (p - (t, sin t, cos t)) - bass t");
    let fields: Vec<(usize, usize)> = shader
        .uniforms
        .iter()
        .map(|u| (u.width, u.offset_bytes))
        .collect();
    assert_eq!(fields, [(1, 0), (1, 4), (1, 8), (1, 12)], "{}", shader.text);
    assert_eq!(shader.size_bytes, 16);
    validate(&shader);
}
