//! Knobs: boxed literals supplied per frame, reaching the shader as uniforms.

use nagelfluh::{
    eval::Tables,
    residual::Op,
    scene::{Track, compile},
    wgsl::emit,
};

fn track() -> Track {
    Track {
        features: vec!["bass".into()],
        duration_seconds: 2.0,
    }
}

fn tables() -> Tables {
    Tables {
        step_seconds: 1.0,
        values: vec![],
        handles: vec![],
    }
}

#[test]
fn a_knob_is_a_uniform_whose_value_changes_no_wgsl() {
    let src = "radius = knob 0.3 (max: 2.0); length p - radius";
    let residual = compile(src, &track()).unwrap();
    assert_eq!(residual.knobs.len(), 1);
    let knob = &residual.knobs[0];
    assert_eq!((knob.value, &src[knob.span.clone().unwrap()]), (0.3, "0.3"));
    assert_eq!(knob.control.maximum, Some(2.0));
    let shader = emit(&residual, "f", "S").unwrap();
    assert_eq!(shader.uniforms.len(), 1);
    let at = |value: f32| {
        let frame = residual.frame_with_knobs(&|_, _| 0.0, &|_, _| 0.0, &tables(), &[value]);
        shader.pack(&frame)[0]
    };
    assert_eq!((at(0.3), at(1.5)), (0.3, 1.5));
    let again = emit(&compile(src, &track()).unwrap(), "f", "S").unwrap();
    assert_eq!(again.text, shader.text);
}

#[test]
fn a_knob_takes_the_control_of_the_parameter_it_is_plugged_into() {
    let residual = compile("length p - smooth (knob 0.1) bass t", &track()).unwrap();
    let control = &residual.knobs[0].control;
    assert_eq!(
        (control.unit.as_deref(), control.minimum),
        (Some("s"), Some(0.0))
    );
}

#[test]
fn a_knob_as_a_loop_count_makes_a_loop_counted_per_frame() {
    let residual = compile("(iterate (knob 3) (x => x * 2.0) p).0 - 1.0", &track()).unwrap();
    assert!(
        residual
            .program
            .nodes
            .iter()
            .any(|n| matches!(n.op, Op::Iterate(_)))
    );
    assert!(residual.knobs[0].whole);
}
