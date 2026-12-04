//! A function given to a module's constant: opened on fresh numbers, lowered as a function of
//! the residual program, emitted as WGSL of its own, and handed to a constant that computes a
//! value of a base type once per frame.

use std::sync::Arc;

use nagelfluh::{
    eval::Inputs,
    host::Host,
    modules::{scene, track},
    residual::{Op, Stage},
    scene::{CompileError, Compiled, compile, sources_of},
    wgsl::{Functions, emit, emit_function},
};
use nagelfluh_module::{
    ColourRole, Constant, Control, Declaration, Function, Handle, Kind, Module, Parameter,
    RealisationError, Realisations, Type, Value,
};

/// A module with `probe.at`, a constant taking a function of three numbers and a number.
fn probe() -> Module {
    let parameter = |name: &str, ty| Parameter {
        name: name.into(),
        ty,
        control: Control::default(),
    };
    let at = Constant {
        parameters: vec![
            parameter("shape", Type::function(Type::num(3), Type::num(1))),
            parameter("scale", Type::num(1)),
        ],
        result: Type::num(1),
        widths: None,
        componentwise: false,
        realisations: Realisations {
            frame: Some(Arc::new(|_| Ok(Value::scalar(0.0)))),
            ..Realisations::default()
        },
    };
    Module {
        name: "probe".into(),
        requires: vec![],
        declarations: vec![Declaration {
            name: "at".into(),
            kind: Kind::Constant(at),
            tooltip: None,
            colour: ColourRole::Number,
        }],
    }
}

/// What `paint.draw` makes: the function it was given and the exposure, as it received them.
#[derive(Debug, PartialEq)]
struct Picture {
    shape: Function,
    exposure: f64,
}

/// A module with a base type `Picture` and `paint.draw`, which makes one per frame from a
/// function of three numbers and a number.
fn paint() -> Module {
    let parameter = |name: &str, ty| Parameter {
        name: name.into(),
        ty,
        control: Control::default(),
    };
    let draw = Constant {
        parameters: vec![
            parameter("shape", Type::function(Type::num(3), Type::num(1))),
            parameter("exposure", Type::num(1)),
        ],
        result: Type::named("Picture"),
        widths: None,
        componentwise: false,
        realisations: Realisations {
            frame: Some(Arc::new(|arguments| match arguments {
                [Value::Function(shape), Value::Number(exposure)] => {
                    let picture = Picture {
                        shape: shape.clone(),
                        exposure: exposure[0],
                    };
                    Ok(Value::Handle(Handle::new("Picture", "paint", picture)))
                }
                _ => Err(RealisationError::Failed {
                    declaration: "draw".into(),
                    message: "wants a function and a number".into(),
                }),
            })),
            ..Realisations::default()
        },
    };
    let declaration = |name: &str, kind| Declaration {
        name: name.into(),
        kind,
        tooltip: None,
        colour: ColourRole::Number,
    };
    Module {
        name: "paint".into(),
        requires: vec![],
        declarations: vec![
            declaration("Picture", Kind::Type),
            declaration("draw", Kind::Constant(draw)),
        ],
    }
}

fn host() -> Host {
    Host::new()
        .with_native(track::module(&["rms", "onset_strength"]))
        .with_native(probe())
        .with_native(paint())
        .with_directory(concat!(env!("CARGO_MANIFEST_DIR"), "/modules"))
}

fn compiled(source: &str) -> Result<Compiled, CompileError> {
    compile(source, &sources_of(&scene::module()), &host())
}

fn residual(source: &str) -> nagelfluh::residual::Residual {
    match compiled(source) {
        Ok(compiled) => compiled.residual,
        Err(error) => panic!("{}", error.render(source)),
    }
}

const HEAD: &str = "use sdf;\nuse track;\nuse probe;\n";
const SIGNALS: &str = "
kick = clamp (track.envelope 0.01 0.35 track.onset_strength t / 6.0) 0.0 1.0;
level = clamp (track.smooth 0.5 track.rms t / 0.4) 0.0 1.0;
";
const SHAPE: &str = "
body = max (sdf.box p ((0.35, 0.35, 0.35) * (1.0 + 0.4 * kick)) - 0.02) (0.45 + 0.12 * level - length p);
corner = sdf.fold_abs p - (0.6, 0.6, 0.6) * (1.0 + 0.5 * kick);
satellites = sdf.sphere corner 0.1;
";

/// The scene as it is written today: `p` a given, the distance provided.
fn given_p() -> String {
    format!(
        "{HEAD}open given (p: (Num, Num, Num), t: Num);\n{SIGNALS}{SHAPE}provide min body satellites"
    )
}

/// The same shape as a function of `p`, given to `probe.at`.
fn function_of_p() -> String {
    format!(
        "{HEAD}open given (t: Num);\n{SIGNALS}shape = (p :: (Num, Num, Num)) => ({SHAPE}min body satellites);\nprovide probe.at shape 1.0"
    )
}

/// The lines of a shader's function body, without the names of nodes, uniforms and parameters,
/// which depend on the order of lowering.
fn shape_of(text: &str) -> Vec<String> {
    let body = text.split_once("fn ").map_or(text, |(_, body)| body);
    let mut lines: Vec<String> = body
        .lines()
        .skip(1)
        .map(|line| {
            let mut out = String::new();
            let mut digits = false;
            for c in line.trim().chars() {
                match (c.is_ascii_digit(), digits) {
                    (true, true) => {}
                    (true, false) if out.ends_with(['n', 'u']) => {
                        out.push('#');
                        digits = true;
                    }
                    _ => {
                        out.push(c);
                        digits = false;
                    }
                }
            }
            out.replace("p.", "x.").replace("(p", "(x")
        })
        .collect();
    lines.sort();
    lines
}

#[test]
fn a_function_given_to_a_constant_is_a_function_of_the_program() {
    let residual = residual(&function_of_p());
    let program = &residual.program;
    assert_eq!(program.functions.len(), 1);
    let function = &program.functions[0];
    assert_eq!(function.parameters.len(), 1);
    assert_eq!(function.parameters[0].width, 3);
    assert_eq!(program.nodes[function.result].stage, Stage::Pixel);
    let result = &program.nodes[program.result];
    assert!(matches!(result.op, Op::Primitive(_)), "{:?}", result.op);
    let given = &program.nodes[result.children[0]];
    assert!(matches!(given.op, Op::Function(0)), "{:?}", given.op);
}

#[test]
fn its_wgsl_is_the_wgsl_of_the_scene_with_a_given_position() {
    let old = residual(&given_p());
    let old = emit(&old, "distance", "Scene").unwrap();
    let new = residual(&function_of_p());
    let new = emit_function(&new.program, 0, "distance", "Scene").unwrap();
    assert_eq!(shape_of(&new.text), shape_of(&old.text), "{}", new.text);
    assert_eq!(new.uniforms.len(), old.uniforms.len());
    assert!(
        new.text
            .contains("fn distance(x: vec3<f32>, u: Scene) -> f32")
    );
}

#[test]
fn a_function_that_gives_no_number_is_an_error_where_it_is_given() {
    let source = format!(
        "{HEAD}open given (t: Num);\nshape = (p :: (Num, Num, Num)) => \"far\";\nprovide probe.at shape 1.0"
    );
    let Err(error) = compiled(&source) else {
        panic!("a scene of a shape that gives no number");
    };
    assert!(
        error.render(&source).contains("number"),
        "{}",
        error.render(&source)
    );
}

#[test]
fn a_function_of_the_wrong_width_is_an_error_where_it_is_given() {
    let source = format!(
        "{HEAD}open given (t: Num);\nshape = (p :: (Num, Num)) => length p;\nprovide probe.at shape 1.0"
    );
    assert!(compiled(&source).is_err());
}

const PAINTED: &str = "use paint;
open given (t: Num);
shape = (p :: (Num, Num, Num)) => length p - (1.0 + 0.2 * sin t);
provide paint.draw shape (2.0 * t)";

/// The picture the scene `PAINTED` provides at `time`.
fn picture_at(time: f32) -> Picture {
    let residual = residual(PAINTED);
    let functions = Functions::of(&residual.program).unwrap();
    let givens = scene::givens([0.0; 3], time);
    let frame = residual.frame_made(&Inputs::givens(&givens), &functions);
    let Some(Value::Handle(handle)) = &frame.made[residual.program.result] else {
        panic!("no picture: {:?}", frame.made);
    };
    let picture: &Picture = handle.payload("test").unwrap();
    Picture {
        shape: picture.shape.clone(),
        exposure: picture.exposure,
    }
}

#[test]
fn a_scene_may_provide_a_value_of_a_base_type_computed_per_frame() {
    let residual = residual(PAINTED);
    let result = &residual.program.nodes[residual.program.result];
    assert_eq!(result.stage, Stage::Frame);
    assert!(result.op.holds_no_number());
    let (early, late) = (picture_at(0.0), picture_at(1.0));
    assert_eq!(early.exposure, 0.0);
    assert_eq!(late.exposure, 2.0);
}

#[test]
fn the_constant_receives_the_function_as_text_and_this_frames_uniforms() {
    let (early, late) = (picture_at(0.0), picture_at(1.0));
    let signature = "fn function_0(x: vec3<f32>, u: Uniforms0) -> f32";
    assert!(early.shape.wgsl.contains(signature), "{}", early.shape.wgsl);
    assert_eq!(early.shape.wgsl, late.shape.wgsl);
    assert_eq!(&*early.shape.name, "function_0");
    assert_eq!(early.shape.uniforms[0], 1.0);
    assert_eq!(late.shape.uniforms[0], 1.0 + 0.2 * 1.0_f32.sin());
}

#[test]
fn the_text_of_the_function_is_valid_wgsl() {
    let shape = picture_at(0.0).shape;
    let module = format!(
        "{}
@group(0) @binding(0) var<uniform> uniforms: {};

@fragment
fn main(@builtin(position) position: vec4<f32>) -> @location(0) vec4<f32> {{
    return vec4<f32>({}(position.xyz, uniforms));
}}
",
        shape.wgsl, shape.uniform_struct, shape.name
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

#[test]
fn a_per_frame_value_read_per_pixel_is_an_error() {
    let source = "use paint;
open given (p: (Num, Num, Num), t: Num);
provide paint.draw (q => length q) p.0";
    assert!(compiled(source).is_err());
}
