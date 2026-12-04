//! The filters of a signal: `smooth seconds signal time`, a one-pole low pass with time
//! constant `seconds`, and `envelope attack release signal time`, rising with time constant
//! `attack` and falling with `release`. Each runs over a whole tabulated signal; the kernel
//! describes where it is read (`kernel/filter.rs`), the host tabulates (`eval::tabulate`).

use std::sync::Arc;

use crate::kernel::{Filter, Term, filter_function};

/// Low pass with a time constant in seconds.
#[derive(Debug)]
pub struct Smooth;

/// Follows rises with one time constant and falls with another, in seconds.
#[derive(Debug)]
pub struct Envelope;

impl Filter for Smooth {
    fn name(&self) -> &str {
        "smooth"
    }

    fn parameters(&self) -> usize {
        1
    }

    fn run(&self, parameters: &[f32], step_seconds: f32, input: &[f32]) -> Vec<f32> {
        let seconds = parameters[0];
        follow(input, step_seconds, |_, _| seconds)
    }
}

impl Filter for Envelope {
    fn name(&self) -> &str {
        "envelope"
    }

    fn parameters(&self) -> usize {
        2
    }

    fn run(&self, parameters: &[f32], step_seconds: f32, input: &[f32]) -> Vec<f32> {
        let (attack, release) = (parameters[0], parameters[1]);
        follow(input, step_seconds, |x, level| {
            if x > level { attack } else { release }
        })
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

/// The filters by name, as values of the environment.
pub fn filters() -> Vec<(String, Term)> {
    let all: [Arc<dyn Filter>; 2] = [Arc::new(Smooth), Arc::new(Envelope)];
    all.into_iter()
        .map(|filter| (filter.name().to_owned(), filter_function(filter)))
        .collect()
}
