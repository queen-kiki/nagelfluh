//! The givens of a scene as a module: the position `p` per pixel and the time `t` per frame.

use nagelfluh_module::{ColourRole, Declaration, Given, GivenStage, Kind, Module, Type};

pub const NAME: &str = "scene";
/// The position, `Num 3`; in WGSL the scene function's parameter `p`.
pub const POSITION: &str = "p";
/// The time of the frame in seconds, `Num 1`.
pub const TIME: &str = "t";

pub fn module() -> Module {
    let given = |name: &str, ty, stage| Declaration {
        name: name.into(),
        kind: Kind::Given(Given { ty, stage }),
        tooltip: None,
        colour: ColourRole::Number,
    };
    Module {
        name: NAME.into(),
        requires: vec![],
        declarations: vec![
            given(
                POSITION,
                Type::num(3),
                GivenStage::Pixel {
                    wgsl: POSITION.into(),
                },
            ),
            given(TIME, Type::num(1), GivenStage::Frame),
        ],
    }
}

/// The values of this module's givens for a host: the position and the time.
pub fn givens(position: [f32; 3], time: f32) -> impl Fn(&str, usize) -> f32 {
    move |name, component| match name {
        POSITION => position.get(component).copied().unwrap_or(0.0),
        TIME => time,
        _ => 0.0,
    }
}
