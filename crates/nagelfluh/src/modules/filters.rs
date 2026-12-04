//! Filters as a module: `smooth seconds signal` (a one-pole low pass with time constant
//! `seconds`) and `envelope attack release signal` (rising with time constant `attack`, falling
//! with `release`). Each is a constant with a `track` realisation: the language samples the
//! signal over the whole track and hands it over as a `Value::Signal`; the result is the
//! filtered signal, read per frame at the time it is applied to.

use std::sync::Arc;

use nagelfluh_module::{
    ColourRole, Compute, Constant, Control, Declaration, Kind, Module, Parameter, RealisationError,
    Realisations, TrackComputation, Type, Value,
};

pub const NAME: &str = "filters";

pub fn module() -> Module {
    Module {
        name: NAME.into(),
        requires: vec![],
        declarations: vec![
            filter(
                "smooth",
                &["seconds"],
                "Low pass with a time constant",
                Arc::new(smooth),
            ),
            filter(
                "envelope",
                &["attack", "release"],
                "Follows rises and falls",
                Arc::new(envelope),
            ),
        ],
    }
}

/// `(parameters : Num 1)... -> (signal : Num 1 -> Num 1) -> (Num 1 -> Num 1)`.
fn filter(name: &str, parameters: &[&str], tooltip: &str, compute: Compute) -> Declaration {
    let seconds = |name: &str| Parameter {
        name: name.into(),
        ty: Type::num(1),
        control: Control {
            minimum: Some(0.0),
            unit: Some("s".into()),
            ..Control::default()
        },
    };
    let signal = Type::function(Type::num(1), Type::num(1));
    let mut all: Vec<Parameter> = parameters.iter().map(|p| seconds(p)).collect();
    all.push(Parameter {
        name: "signal".into(),
        ty: signal.clone(),
        control: Control::default(),
    });
    let constant = Constant {
        parameters: all,
        result: signal,
        typing: None,
        componentwise: false,
        realisations: Realisations {
            track: Some(TrackComputation { compute }),
            ..Realisations::default()
        },
    };
    Declaration {
        name: name.into(),
        kind: Kind::Constant(constant),
        tooltip: Some(tooltip.into()),
        colour: ColourRole::Signal,
    }
}

/// The parameters as seconds and the signal, or what is wrong with them.
fn arguments<'a>(
    name: &str,
    arguments: &'a [Value],
) -> Result<(Vec<f32>, f32, &'a [f32]), RealisationError> {
    let (signal, parameters) = arguments
        .split_last()
        .ok_or_else(|| RealisationError::Failed {
            declaration: name.into(),
            message: "no signal".into(),
        })?;
    let Value::Signal {
        step_seconds,
        values,
    } = signal
    else {
        let index = arguments.len() - 1;
        return Err(RealisationError::Argument {
            declaration: name.into(),
            index,
            expected: "signal".into(),
        });
    };
    let seconds = parameters
        .iter()
        .enumerate()
        .map(|(index, p)| {
            p.numbers()
                .map(|n| n[0])
                .ok_or_else(|| RealisationError::Argument {
                    declaration: name.into(),
                    index,
                    expected: "number".into(),
                })
        })
        .collect::<Result<Vec<f32>, _>>()?;
    Ok((seconds, *step_seconds, values))
}

/// y[k] = y[k-1] + (x[k] - y[k-1]) g, g = 1 - exp(-step / seconds), starting at the first input,
/// so a step reaches 1 - 1/e of its height after `seconds`. `gain_for` picks the time constant
/// per sample from the input and the level.
fn follow(input: &[f32], step_seconds: f32, gain_for: impl Fn(f32, f32) -> f32) -> Vec<f32> {
    let mut level = input.first().copied().unwrap_or(0.0);
    input
        .iter()
        .map(|&x| {
            let seconds = gain_for(x, level);
            level += (x - level) * (1.0 - (-step_seconds / seconds).exp());
            level
        })
        .collect()
}

fn smooth(arguments: &[Value]) -> Result<Value, RealisationError> {
    let (seconds, step_seconds, input) = self::arguments("smooth", arguments)?;
    let values = follow(input, step_seconds, |_, _| seconds[0]);
    Ok(Value::Signal {
        step_seconds,
        values,
    })
}

fn envelope(arguments: &[Value]) -> Result<Value, RealisationError> {
    let (seconds, step_seconds, input) = self::arguments("envelope", arguments)?;
    let (attack, release) = (seconds[0], seconds[1]);
    let values = follow(input, step_seconds, |x, level| {
        if x > level { attack } else { release }
    });
    Ok(Value::Signal {
        step_seconds,
        values,
    })
}
