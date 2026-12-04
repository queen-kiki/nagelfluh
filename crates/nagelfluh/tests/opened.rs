//! A function given to a module's constant: opened on fresh numbers, lowered as a function of
//! the residual program, emitted as WGSL of its own.

use std::sync::Arc;

use nagelfluh::{
    host::Host,
    modules::{scene, track},
    residual::{Op, Stage},
    scene::{CompileError, Compiled, compile, sources_of},
    wgsl::{emit, emit_function},
};
use nagelfluh_module::{
    ColourRole, Constant, Control, Declaration, Kind, Module, Parameter, Realisations, Type, Value,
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

fn host() -> Host {
    Host::new()
        .with_native(track::module(&["rms", "onset_strength"]))
        .with_native(probe())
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
