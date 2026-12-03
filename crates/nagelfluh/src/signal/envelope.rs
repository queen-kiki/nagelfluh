//! `envelope attack release signal`: follows a rising signal with time constant `attack` and a
//! falling one with time constant `release`, both in seconds.

use super::Filter;

#[derive(Debug)]
pub struct Envelope;

impl Filter for Envelope {
    fn name(&self) -> &'static str {
        "envelope"
    }

    fn parameters(&self) -> &'static [&'static str] {
        &["attack", "release"]
    }

    fn run(&self, parameters: &[f32], input: &[f32], step_seconds: f32) -> Vec<f32> {
        let gain = |seconds: f32| 1.0 - (-step_seconds / seconds).exp();
        let (attack, release) = (gain(parameters[0]), gain(parameters[1]));
        let mut level = input.first().copied().unwrap_or(0.0);
        input
            .iter()
            .map(|x| {
                let gain = if *x > level { attack } else { release };
                level += (x - level) * gain;
                level
            })
            .collect()
    }
}
