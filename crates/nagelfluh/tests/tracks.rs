//! Whole-track values: an input of a module's base type, operators on such values (constants
//! with a `track` realisation) and readers of them per frame (a `frame` realisation); the
//! findings of a wrong type; their lowering to handles computed once per edit through a memo
//! the host keeps; and `scenes/low_kick.nf` against the same analysis done in Rust.

use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};

use nagelfluh::{
    eval::{Inputs, TrackMemo},
    host::Host,
    kernel::{FindingKind, Severity},
    modules::scene,
    parse::{Supply, core_environment, evaluate_parsed, parse_file, print},
    residual::{LowerError, Op, Stage, TrackArgument, TrackSource},
    scene::{CompileError, Compiled, Source, compile, sources_of},
};
use nagelfluh_module::{
    ColourRole, Constant, Control, Declaration, Handle, Kind, Module, Parameter, Realisations,
    TrackComputation, Type, Value,
};

/// The samples of a wave, one per second, and the count of `louder` runs on the waves made from
/// it. The count travels with the wave, not the module: computed unknowns are interned by the
/// primitive's name across the process, so tests running at once share their modules' constants.
struct Samples(Vec<f64>, Arc<AtomicUsize>);

fn samples_of(value: &Value) -> Result<&Samples, nagelfluh_module::RealisationError> {
    let Value::Handle(handle) = value else {
        unreachable!("the bridge passes a handle for a base type")
    };
    Ok(handle.payload::<Samples>("waves")?)
}

/// A module with base types `Wave` and `Peak`, `louder gain wave` (a wave, its runs counted in
/// `Samples`), `peak wave` (a peak), and `level wave time`, read per frame: the sample at
/// that second.
fn waves() -> Module {
    let parameter = |name: &str, ty| Parameter {
        name: name.into(),
        ty,
        control: Control::default(),
    };
    let declaration = |name: &str, kind| Declaration {
        name: name.into(),
        kind,
        tooltip: None,
        colour: ColourRole::Track,
    };
    let track = |compute: nagelfluh_module::Compute| Realisations {
        track: Some(TrackComputation { compute }),
        ..Realisations::default()
    };
    let louder = Constant {
        parameters: vec![
            parameter("gain", Type::num(1)),
            parameter("wave", Type::named("Wave")),
        ],
        result: Type::named("Wave"),
        widths: None,
        componentwise: false,
        realisations: track(Arc::new(move |a| {
            let gain = a[0].numbers().unwrap()[0];
            let wave = samples_of(&a[1])?;
            wave.1.fetch_add(1, Ordering::Relaxed);
            let louder = wave.0.iter().map(|x| x * gain).collect();
            let samples = Samples(louder, wave.1.clone());
            Ok(Value::Handle(Handle::new("Wave", "waves", samples)))
        })),
    };
    let peak = Constant {
        parameters: vec![parameter("wave", Type::named("Wave"))],
        result: Type::named("Peak"),
        widths: None,
        componentwise: false,
        realisations: track(Arc::new(|a| {
            let peak = samples_of(&a[0])?.0.iter().copied().fold(0.0, f64::max);
            Ok(Value::Handle(Handle::new(
                "Peak",
                "waves",
                Samples(vec![peak], Arc::default()),
            )))
        })),
    };
    let level = Constant {
        parameters: vec![
            parameter("wave", Type::named("Wave")),
            parameter("time", Type::num(1)),
        ],
        result: Type::num(1),
        widths: None,
        componentwise: false,
        realisations: Realisations {
            frame: Some(Arc::new(|a| {
                let second = a[1].numbers().unwrap()[0] as usize;
                let samples = &samples_of(&a[0])?.0;
                Ok(Value::scalar(samples.get(second).copied().unwrap_or(0.0)))
            })),
            ..Realisations::default()
        },
    };
    Module {
        name: "waves".into(),
        requires: vec![],
        declarations: vec![
            declaration("Wave", Kind::Type),
            declaration("Peak", Kind::Type),
            declaration("louder", Kind::Constant(louder)),
            declaration("peak", Kind::Constant(peak)),
            declaration("level", Kind::Constant(level)),
        ],
    }
}

const HEADER: &str = "use waves;\nin = given (p: (Num, Num, Num), t: Num, wave: waves.Wave);\n";

/// The scene's sources and `wave` at the track stage.
fn sources() -> Vec<Source> {
    let mut sources = sources_of(&scene::module());
    sources.push(Source {
        label: "wave".into(),
        name: "wave".into(),
        width: 1,
        stage: Stage::Track,
    });
    sources
}

fn compiled(host: &Host, body: &str) -> Result<Compiled, CompileError> {
    compile(&format!("{HEADER}{body}"), &sources(), host)
}

/// The wave the host binds to `wave`: 0.1, 0.2, 0.3 at seconds 0, 1, 2.
fn wave() -> Value {
    wave_counting(Arc::default())
}

/// `wave`, counting the `louder` runs on it in `computed`.
fn wave_counting(computed: Arc<AtomicUsize>) -> Value {
    let samples = Samples(vec![0.1, 0.2, 0.3], computed);
    Value::Handle(Handle::new("Wave", "host", samples))
}

/// The distance at the origin at each of `times`, the whole-track values through `memo`.
fn distances(compiled: &Compiled, memo: &mut TrackMemo, times: &[f32]) -> Vec<f32> {
    let wave = wave();
    distances_with(compiled, memo, times, &wave)
}

fn distances_with(
    compiled: &Compiled,
    memo: &mut TrackMemo,
    times: &[f32],
    wave: &Value,
) -> Vec<f32> {
    let inputs = |name: &str| (name == "wave").then(|| wave.clone());
    let tables = compiled
        .residual
        .tabulate_with(3.0, &|_, _| 0.0, &[], &inputs, memo)
        .unwrap();
    times
        .iter()
        .map(|&time| {
            let givens = move |name: &str, _: usize| if name == "t" { time } else { 0.0 };
            let inputs = Inputs {
                tables: &tables,
                ..Inputs::givens(&givens)
            };
            compiled.residual.distance_with(&inputs)
        })
        .collect()
}

#[test]
fn an_input_of_a_base_type_is_one_value_of_it() {
    let host = Host::new().with_native(waves());
    let source = format!("{HEADER}provide in.wave");
    let parsed = parse_file(&source, &core_environment(), &host).unwrap();
    let checked = evaluate_parsed(&parsed, Supply::Types).unwrap();
    assert_eq!(print(&checked.value.unwrap()), "Wave");
    let compiled = compiled(&host, "provide waves.level in.wave in.t").unwrap();
    let handles = &compiled.residual.handles;
    assert!(matches!(handles.as_slice(), [TrackSource::Input(input)] if &*input.name == "wave"));
    assert_eq!(
        distances(&compiled, &mut TrackMemo::default(), &[1.0]),
        [0.2]
    );
}

#[test]
fn an_operator_on_a_whole_track_value_gives_one_of_its_result_type() {
    let host = Host::new().with_native(waves());
    let source = format!("{HEADER}provide waves.peak (waves.louder 2.0 in.wave)");
    let parsed = parse_file(&source, &core_environment(), &host).unwrap();
    let checked = evaluate_parsed(&parsed, Supply::Types).unwrap();
    assert_eq!(print(&checked.value.unwrap()), "Peak");
    let compiled = compiled(&host, "provide waves.level (waves.louder 2.0 in.wave) in.t").unwrap();
    let [TrackSource::Input(_), TrackSource::Apply { arguments, .. }] =
        compiled.residual.handles.as_slice()
    else {
        panic!("{:?}", compiled.residual.handles)
    };
    assert_eq!(
        arguments,
        &[TrackArgument::Numbers(vec![2.0]), TrackArgument::Handle(0)]
    );
    let read = distances(&compiled, &mut TrackMemo::default(), &[0.0, 2.0]);
    assert!(
        (read[0] - 0.2).abs() < 1e-6 && (read[1] - 0.6).abs() < 1e-6,
        "{read:?}"
    );
}

#[test]
fn two_operators_chain() {
    let host = Host::new().with_native(waves());
    let body = "provide waves.level (waves.louder 3.0 (waves.louder 2.0 in.wave)) in.t";
    let compiled = compiled(&host, body).unwrap();
    assert_eq!(compiled.residual.handles.len(), 3);
    let read = distances(&compiled, &mut TrackMemo::default(), &[1.0]);
    assert!((read[0] - 1.2).abs() < 1e-6, "{read:?}");
}

#[test]
fn a_reading_runs_per_frame_and_not_per_pixel() {
    let host = Host::new().with_native(waves());
    let compiled = compiled(&host, "provide length in.p - waves.level in.wave in.t").unwrap();
    let nodes = &compiled.residual.program.nodes;
    let read = nodes
        .iter()
        .find(|n| matches!(&n.op, Op::Primitive(p) if p.name() == "level"))
        .unwrap();
    assert_eq!(read.stage, Stage::Frame);
    let error = compiled_error(&host, "provide waves.level in.wave in.p.0");
    assert!(
        matches!(error, CompileError::Lower(LowerError::TimeOfPixel { .. })),
        "{error:?}"
    );
}

fn compiled_error(host: &Host, body: &str) -> CompileError {
    compiled(host, body).expect_err("an error")
}

#[test]
fn a_wrong_type_given_to_an_operator_is_an_error_at_its_application() {
    let host = Host::new().with_native(waves());
    for (body, applied) in [
        (
            "provide waves.level (waves.louder 2.0 1.0) in.t",
            "waves.louder 2.0 1.0",
        ),
        (
            "provide waves.level (waves.louder 2.0 (waves.peak in.wave)) in.t",
            "waves.louder 2.0 (waves.peak in.wave)",
        ),
        (
            "provide waves.level in.wave in.wave",
            "waves.level in.wave in.wave",
        ),
    ] {
        let CompileError::Check { parsed, findings } = compiled_error(&host, body) else {
            panic!("{body}")
        };
        let source = format!("{HEADER}{body}");
        let found: Vec<(&FindingKind, &str)> = findings
            .iter()
            .filter(|f| f.severity() == Severity::Error)
            .filter_map(|f| Some((&f.kind, &source[parsed.span(f.place?)?])))
            .collect();
        assert!(
            found
                .iter()
                .any(|(kind, at)| matches!(kind, FindingKind::NothingFits) && *at == applied),
            "{body}: {found:?}"
        );
    }
}

#[test]
fn an_input_of_a_base_type_is_bound_at_the_track_stage() {
    let host = Host::new().with_native(waves());
    let mut sources = sources();
    sources.last_mut().unwrap().stage = Stage::Frame;
    let source = format!("{HEADER}provide waves.level in.wave in.t");
    let error = compile(&source, &sources, &host).err().unwrap();
    assert!(
        matches!(error, CompileError::HandleStage { .. }),
        "{error:?}"
    );
}

#[test]
fn a_whole_track_value_is_computed_once_per_description() {
    let computed = Arc::new(AtomicUsize::new(0));
    let host = Host::new().with_native(waves());
    let mut memo = TrackMemo::default();
    let wave = wave_counting(computed.clone());
    let twice = "x = waves.louder 2.0 in.wave;\n\
                 provide waves.level x in.t + waves.level x (in.t + 1.0)";
    let compiled_twice = compiled(&host, twice).unwrap();
    assert_eq!(compiled_twice.residual.handles.len(), 2);
    let read = distances_with(&compiled_twice, &mut memo, &[0.0, 1.0, 2.0], &wave);
    assert!((read[0] - 0.6).abs() < 1e-6, "{read:?}");
    assert_eq!(
        computed.load(Ordering::Relaxed),
        1,
        "read at many times, used twice"
    );

    let renamed = "louder_wave = waves.louder (1.0 + 1.0) in.wave;\n\
                   provide   length in.p - waves.level louder_wave in.t";
    distances_with(&compiled(&host, renamed).unwrap(), &mut memo, &[0.0], &wave);
    assert_eq!(computed.load(Ordering::Relaxed), 1, "the same description");

    distances_with(&compiled_twice, &mut memo, &[0.0], &wave);
    let changed = "provide waves.level (waves.louder 3.0 in.wave) in.t";
    distances_with(&compiled(&host, changed).unwrap(), &mut memo, &[0.0], &wave);
    assert_eq!(computed.load(Ordering::Relaxed), 2, "another gain");

    let other = Value::Handle(Handle::new(
        "Wave",
        "host",
        Samples(vec![1.0], computed.clone()),
    ));
    distances_with(&compiled_twice, &mut memo, &[0.0], &other);
    assert_eq!(computed.load(Ordering::Relaxed), 3, "another wave");
    assert_eq!(memo.len(), 3);
}

mod low_kick {
    //! `scenes/low_kick.nf` on a synthetic sound, against its analysis done with the audio
    //! crate's operators directly.

    use std::sync::Arc;

    use nagelfluh::{
        eval::{Inputs, TrackMemo},
        host::Host,
        modules::scene,
        residual::Stage,
        scene::{Source, compile, sources_of},
    };
    use viz_audio::{Registry, Sound, Value};

    const RATE: u32 = 22_050;
    const SECONDS: f32 = 3.0;
    /// A kick every half second.
    const KICK_PERIOD: f32 = 0.5;
    /// Agreement of the scene and the analysis in Rust, in units of distance.
    const TOLERANCE: f32 = 1e-4;

    /// Kicks (a decaying 60 Hz sine) every `KICK_PERIOD`, over quiet high noise.
    fn sound() -> Sound {
        let samples = (0..(SECONDS * RATE as f32) as usize)
            .map(|i| {
                let time = i as f32 / RATE as f32;
                let since = time % KICK_PERIOD;
                let kick = (-since * 12.0).exp() * (std::f32::consts::TAU * 60.0 * time).sin();
                let noise = 0.05 * ((i * 7919 % 997) as f32 / 997.0 - 0.5);
                0.8 * kick + noise
            })
            .collect();
        Sound::from_interleaved(samples, 1, RATE).unwrap()
    }

    /// The operator `name` of the audio crate on `inputs` and `parameters`.
    fn run(name: &str, parameters: &[f64], inputs: &[&Value]) -> Value {
        let registry = Registry::standard();
        let operator = registry.get(name).unwrap();
        operator.compute(inputs, parameters).unwrap()
    }

    /// The first column of a curve at `time`.
    fn read(curve: &Value, time: f32) -> f32 {
        let mut out = vec![0.0; curve.width()];
        curve.read(f64::from(time), &mut out);
        out[0]
    }

    /// `low_kick.nf` written in Rust: the analysis, then the distance at `p` and `time` with
    /// its knobs as written.
    fn expected(sound: &Value, p: [f32; 3], time: f32) -> f32 {
        let band = run("band_pass", &[40.0, 120.0], &[sound]);
        let spectra = run("stft", &[2048.0, 512.0], &[&band]);
        let low = run("mel", &[64.0, 80.0], &[&spectra]);
        let strength = run("onset_strength", &[3.0], &[&low]);
        let maximum = run("band_maximum", &[], &[&low]);
        let onsets = run(
            "onset_pick",
            &[2.0, 0.1, 50.0, 0.07],
            &[&strength, &maximum],
        );
        let pulses = run("trigger", &[200.0, 0.0], &[&onsets]);
        let envelope = run("envelope", &[0.005, 0.3], &[&pulses]);
        let rms = run("rms", &[2048.0, 512.0], &[sound]);
        let kick = read(&envelope, time).clamp(0.0, 1.0);
        let level = (read(&rms, time) / 0.4).clamp(0.0, 1.0);
        let size = 0.3 + 0.25 * kick;
        let q = p.map(|x| x.abs() - size);
        let outside = q.map(|x| x.max(0.0));
        let length = |v: [f32; 3]| v.iter().map(|x| x * x).sum::<f32>().sqrt();
        let inside = q[0].max(q[1]).max(q[2]).min(0.0);
        let body = length(outside) + inside - 0.03;
        let corner = p.map(|x| x.abs() - 0.7 * (1.0 + 0.3 * level));
        let satellites = length(corner) - 0.08;
        body.min(satellites)
    }

    #[test]
    fn low_kick_is_its_analysis_in_rust() {
        let host = Host::new()
            .with_native(viz_data::module::module())
            .with_native(viz_audio::module::module())
            .with_directory(concat!(env!("CARGO_MANIFEST_DIR"), "/modules"));
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/scenes/low_kick.nf");
        let source = std::fs::read_to_string(path).unwrap();
        let mut sources = sources_of(&scene::module());
        sources.push(Source {
            label: "sound".into(),
            name: "sound".into(),
            width: 1,
            stage: Stage::Track,
        });
        let compiled =
            compile(&source, &sources, &host).unwrap_or_else(|e| panic!("{}", e.render(&source)));
        let sound = Value::Sound(sound());
        let handle = viz_data::module::handle(Arc::new(sound.clone()), "test");
        let inputs = |name: &str| (name == "sound").then(|| handle.clone());
        let tables = compiled
            .residual
            .tabulate_with(
                SECONDS,
                &|_, _| 0.0,
                &[],
                &inputs,
                &mut TrackMemo::default(),
            )
            .unwrap();
        for (p, time) in [
            ([0.3, 0.1, 0.0], 0.02),
            ([0.5, 0.5, 0.2], 0.55),
            ([0.7, 0.75, 0.68], 1.03),
            ([0.0, 0.35, 0.1], 2.51),
        ] {
            let givens = move |name: &str, component: usize| match name {
                "t" => time,
                _ => p[component],
            };
            let inputs = Inputs {
                tables: &tables,
                ..Inputs::givens(&givens)
            };
            let distance = compiled.residual.distance_with(&inputs);
            let rust = expected(&sound, p, time);
            assert!(
                (distance - rust).abs() < TOLERANCE,
                "at {p:?}, {time} s: {distance} against {rust}"
            );
        }
    }
}
