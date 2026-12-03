//! `smooth seconds signal`: a one-pole low pass with time constant `seconds`.

use super::Filter;

#[derive(Debug)]
pub struct Smooth;

impl Filter for Smooth {
    fn name(&self) -> &'static str {
        "smooth"
    }

    fn parameters(&self) -> &'static [&'static str] {
        &["seconds"]
    }

    /// y[k] = y[k-1] + (x[k] - y[k-1]) (1 - exp(-step / seconds)), starting at the first input,
    /// so a step reaches 1 - 1/e of its height after `seconds`.
    fn run(&self, parameters: &[f32], input: &[f32], step_seconds: f32) -> Vec<f32> {
        let gain = 1.0 - (-step_seconds / parameters[0]).exp();
        let mut level = input.first().copied().unwrap_or(0.0);
        input
            .iter()
            .map(|x| {
                level += (x - level) * gain;
                level
            })
            .collect()
    }
}
