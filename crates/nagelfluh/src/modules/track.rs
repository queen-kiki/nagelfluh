//! A track as a module: its features, functions of time the host supplies per frame (`rms`,
//! `mel_2`), and the filters of a signal, `smooth seconds signal time`, a one-pole low pass with
//! time constant `seconds`, and `envelope attack release signal time`, rising with time constant
//! `attack` and falling with `release`. Written against the glue crate like any host's module;
//! which features exist is the caller's list.

use std::sync::Arc;

use nagelfluh_module::{
    ColourRole, Constant, Control, Declaration, FilterRun, Kind, Module, Parameter, Realisations,
    Type,
};

/// The name of this module.
pub const NAME: &str = "track";

/// The module with the features named `features`, `smooth` and `envelope`.
pub fn module(features: &[&str]) -> Module {
    let mut declarations: Vec<Declaration> = features.iter().map(|name| feature(name)).collect();
    let smooth: FilterRun = Arc::new(|parameters, step, input| {
        let seconds = parameters[0];
        follow(input, step, |_, _| seconds)
    });
    let envelope: FilterRun = Arc::new(|parameters, step, input| {
        let (attack, release) = (parameters[0], parameters[1]);
        follow(
            input,
            step,
            |x, level| if x > level { attack } else { release },
        )
    });
    declarations.push(filter("smooth", &["seconds"], smooth));
    declarations.push(filter("envelope", &["attack", "release"], envelope));
    Module {
        name: NAME.into(),
        requires: vec![],
        declarations,
    }
}

fn parameter(name: &str, ty: Type) -> Parameter {
    Parameter {
        name: name.into(),
        ty,
        control: Control::default(),
    }
}

/// A feature: one number at a time in seconds, supplied by the host.
fn feature(name: &str) -> Declaration {
    let constant = Constant {
        parameters: vec![parameter("time", Type::num(1))],
        result: Type::num(1),
        widths: None,
        componentwise: false,
        realisations: Realisations {
            supplied: true,
            ..Realisations::default()
        },
    };
    Declaration {
        name: name.into(),
        kind: Kind::Constant(constant),
        tooltip: None,
        colour: ColourRole::Signal,
    }
}

/// A filter: its numbers in seconds, the signal, the time it is read at.
fn filter(name: &str, numbers: &[&str], run: FilterRun) -> Declaration {
    let mut parameters: Vec<Parameter> =
        numbers.iter().map(|n| parameter(n, Type::num(1))).collect();
    parameters.push(parameter(
        "signal",
        Type::function(Type::num(1), Type::num(1)),
    ));
    parameters.push(parameter("time", Type::num(1)));
    let constant = Constant {
        parameters,
        result: Type::num(1),
        widths: None,
        componentwise: false,
        realisations: Realisations {
            filter: Some(run),
            ..Realisations::default()
        },
    };
    Declaration {
        name: name.into(),
        kind: Kind::Constant(constant),
        tooltip: None,
        colour: ColourRole::Signal,
    }
}

/// y[k] = y[k-1] + (x[k] - y[k-1]) g, g = 1 - exp(-step / seconds), starting at the first input,
/// so a step reaches 1 - 1/e of its height after `seconds`. `seconds_for` picks the time
/// constant per sample from the input and the level.
pub fn follow(input: &[f32], step_seconds: f32, seconds_for: impl Fn(f32, f32) -> f32) -> Vec<f32> {
    let mut level = input.first().copied().unwrap_or(0.0);
    input
        .iter()
        .map(|&x| {
            let seconds = seconds_for(x, level);
            level += (x - level) * (1.0 - (-step_seconds / seconds).exp());
            level
        })
        .collect()
}
