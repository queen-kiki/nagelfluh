//! Emitted WGSL: valid in a minimal module, shared nodes once, uniforms fed by the frame stage,
//! loops with a named bound.

use nagelfluh::{
    eval::Inputs,
    host::Host,
    modules::{scene, track},
    residual::{Residual, Stage},
    scene::{Source, compile, sources_of},
    wgsl::{Shader, emit},
};

const TOLERANCE: f32 = 1e-5;

const INPUTS: &str = "use math;\nuse track;\nin = given (p: (Num, Num, Num), t: Num);\nmin = math.min;\nmax = math.max;\nabs = math.abs;\nsin = math.sin;\ncos = math.cos;\nfloor = math.floor;\ncount = math.count;\nclamp = math.clamp;\nmix = math.mix;\nlength = math.length;\ndot = math.dot;\nnormalize = math.normalize;\nsmooth = track.smooth;\nenvelope = track.envelope;\nbass = track.bass;\n";

fn scene(body: &str) -> Residual {
    let src = format!("{INPUTS}{body}");
    match compile(&src, &sources_of(&scene::module()), &host()) {
        Ok(compiled) => compiled.residual,
        Err(e) => panic!("{}", e.render(&src)),
    }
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

fn shader(body: &str) -> Shader {
    emit(&scene(body), "distance_to_scene", "Scene").unwrap()
}

const SCENES: [&str; 5] = [
    "provide length in.p - 1.0",
    "b = (1.0, 0.5, 0.25); q = abs in.p - b;
     provide length (max q 0.0) + min (max q.0 (max q.1 q.2)) 0.0",
    "provide length in.p - (1.0 + 0.2 * sin in.t)",
    "n = normalize in.p; provide dot n (0.0, 1.0, 0.0) + (max (n * 2.0) 0.5).1",
    "provide (iterate (floor (3.0 + in.t)) ((z :: (Num, Num, Num)) => abs z * 1.5 - 0.5) in.p).0",
];

#[test]
fn scenes_validate() {
    for body in SCENES {
        validate(&shader(body));
    }
}

#[test]
fn a_constant_scene_folds_to_a_literal() {
    let shader = shader("provide 1.0 + 2.0");
    assert!(shader.uniforms.is_empty());
    assert!(shader.text.contains("return 3.0;"), "{}", shader.text);
    validate(&shader);
}

#[test]
fn shared_nodes_are_emitted_once() {
    let text = shader(SCENES[1]).text;
    assert_eq!(text.matches("abs(p.x)").count(), 1, "{text}");
    let text = shader("a = length in.p; provide a * a + a").text;
    assert_eq!(text.matches("length(").count(), 1, "{text}");
}

#[test]
fn frame_nodes_become_uniforms() {
    let residual = scene(SCENES[2]);
    let shader = emit(&residual, "distance_to_scene", "Scene").unwrap();
    // `1.0 + 0.2 sin t` is one frame-stage value.
    assert_eq!(shader.uniforms.len(), 1, "{}", shader.text);
    assert!(shader.text.contains("u.u0"));
    assert!(!shader.text.contains("sin("));

    let time = 1.0;
    let frame = residual.frame(&scene::givens([0.0; 3], time));
    let words = shader.pack(&frame);
    let want_radius = 1.0 + 0.2 * time.sin();
    assert!((words[0] - want_radius).abs() < TOLERANCE);
    let distance = residual.distance(&scene::givens([0.0, 3.0, 4.0], time));
    assert!((distance - (5.0 - want_radius)).abs() < TOLERANCE);
}

#[test]
fn uniforms_follow_wgsl_layout() {
    let shader = shader("provide length (in.p - (in.t, sin in.t, cos in.t)) - in.t * 2.0");
    let fields: Vec<(usize, usize)> = shader
        .uniforms
        .iter()
        .map(|u| (u.width, u.offset_bytes))
        .collect();
    assert_eq!(fields, [(1, 0), (1, 4), (1, 8), (1, 12)], "{}", shader.text);
    assert_eq!(shader.size_bytes, 16);
    validate(&shader);
}

#[test]
fn a_loop_with_a_frame_count_has_a_named_bound() {
    let residual = scene(SCENES[4]);
    let text = emit(&residual, "distance_to_scene", "Scene").unwrap().text;
    assert!(
        text.contains("for (var l0_i = 0; l0_i < l0_count; l0_i++)"),
        "{text}"
    );
    // At t = 1.2 the count is floor(4.2) = 4.
    let mut want = [0.9_f32, -0.3, 0.2];
    for _ in 0..4 {
        want = want.map(|z| z.abs() * 1.5 - 0.5);
    }
    let got = residual.distance(&scene::givens([0.9, -0.3, 0.2], 1.2));
    assert!((got - want[0]).abs() < TOLERANCE, "{got} want {}", want[0]);
}

/// `bass` is 0.5 + t.
fn feature(_: &str, time: f32) -> f32 {
    0.5 + time
}

#[test]
fn scenes_with_features_and_filters_validate() {
    for body in [
        "provide length in.p - (1.0 + 0.2 * sin in.t + 0.1 * smooth 0.1 bass in.t)",
        "provide length in.p - envelope 0.01 0.3 (s => 2.0 * bass s) in.t",
        "provide (iterate (floor (3.0 + bass in.t)) ((z :: (Num, Num, Num)) => abs z * 1.5 - 0.5) in.p).0",
    ] {
        validate(&shader(body));
    }
}

#[test]
fn a_filtered_feature_reaches_the_shader_as_a_uniform() {
    let residual = scene("provide length in.p - (1.0 + 0.1 * smooth 0.1 bass in.t)");
    let shader = emit(&residual, "distance_to_scene", "Scene").unwrap();
    assert_eq!(shader.uniforms.len(), 1, "{}", shader.text);
    let tables = residual.tabulate(3.0, &feature, &[]);
    let time = 1.0;
    let givens = scene::givens([0.0; 3], time);
    let inputs = Inputs {
        givens: &givens,
        features: &feature,
        tables: &tables,
        knobs: &[],
    };
    let words = shader.pack(&residual.frame_with(&inputs));
    let want = 1.0 + 0.1 * tables.read(0, time);
    assert!((words[0] - want).abs() < TOLERANCE);
}

#[test]
fn every_scene_validates() {
    let host = Host::new()
        .with_native(track::module(&[
            "rms",
            "onset_strength",
            "mel_2",
            "centroid",
        ]))
        .with_native(viz_data::module::module())
        .with_native(viz_audio::module::module())
        .with_std();
    // `low_kick` analyses a sound, a whole-track value.
    let mut sources = sources_of(&scene::module());
    sources.push(Source {
        label: "sound".into(),
        name: "sound".into(),
        width: 1,
        stage: Stage::Track,
    });
    let fixtures =
        std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures")).unwrap();
    for entry in fixtures {
        let path = entry.unwrap().path();
        if path.extension().is_none_or(|e| e != "nf") {
            continue;
        }
        let name = path.file_name().unwrap().to_str().unwrap();
        // `readings.nf` carries deliberate type errors for the editor's findings tests.
        if name == "readings.nf" {
            continue;
        }
        let source = std::fs::read_to_string(&path).unwrap();
        let compiled = compile(&source, &sources, &host)
            .unwrap_or_else(|e| panic!("{name}: {}", e.render(&source)));
        validate(&emit(&compiled.residual, "distance_to_scene", "Scene").unwrap());
    }
}

/// A uniform whose value a definition is bound to carries that definition's name; a part of a
/// definition's formula carries none.
#[test]
fn a_uniform_is_named_by_its_definition() {
    let source = "use math;
use track;
in = given (p: (Num, Num, Num), t: Num);
level = track.bass in.t;
radius = 1.0 + 0.2 * level;
also = radius;
provide math.length in.p - radius - math.length in.p * (2.0 + level)
";
    let compiled = compile(source, &sources_of(&scene::module()), &host()).unwrap();
    let residual = &compiled.residual;
    let shader = emit(residual, "distance_to_scene", "Scene").unwrap();
    let names: Vec<Option<&str>> = shader
        .uniforms
        .iter()
        .map(|u| {
            let named = residual.names.iter().find(|(node, _)| *node == u.node);
            named.map(|(_, name)| &**name)
        })
        .collect();
    assert!(names.contains(&Some("radius")), "{names:?}");
    assert!(names.contains(&None), "{names:?}");
    assert!(!names.contains(&Some("also")), "{names:?}");
}

/// The modules scenes here may use: a track with `bass`.
fn host() -> Host {
    Host::new().with_native(track::module(&["bass"])).with_std()
}

#[test]
fn int_values_lower_to_i32_and_validate() {
    let source = "\
use math;
p = given (Num, Num, Num);
t = given Num;
n = math.count t;
m = (n * 2 + 1) + (math.floor p.0 * 3);
provide math.length p - m / 10";
    let compiled = compile(
        source,
        &sources_of(&scene::module()),
        &Host::new().with_std(),
    )
    .unwrap();
    let shader = emit(&compiled.residual, "distance_to_scene", "Scene").unwrap();
    assert!(shader.text.contains("i32"), "{}", shader.text);
    validate(&shader);
}
