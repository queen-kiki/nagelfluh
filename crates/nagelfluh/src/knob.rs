//! A knob: a literal boxed in a marker, `knob 0.3`, so it never folds. It is a neutral whose
//! value the host supplies per frame (its boxed literal when nothing overrides it); it lands in
//! the frame stage and reaches the shader as a uniform, so changing it changes no WGSL. Its place
//! in the source (the literal's span) identifies it. Where a number is needed before the frame
//! (an operator's parameter, a filter's), it is read at its boxed value.
//! Knows the kernel and the glue crate's controls.

use std::{
    fmt::{self, Formatter},
    ops::Range,
};

use nagelfluh_module::Control;

use crate::kernel::{Checker, Hint, Symbol, Term, TypeError, nat_type, num_type};

/// The marker. `whole` for an integer literal, a `Nat`; otherwise a `Num 1`. `overrides` are
/// the control fields written in the marker, over the plugged-in parameter's.
#[derive(Clone, Debug)]
pub struct Knob {
    pub value: f32,
    pub whole: bool,
    pub overrides: Control,
    /// The span of the boxed literal: the knob's place.
    pub hint: Hint,
}

impl PartialEq for Knob {
    fn eq(&self, other: &Self) -> bool {
        self.hint.span == other.hint.span && self.value.to_bits() == other.value.to_bits()
    }
}

impl Symbol for Knob {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        match self.whole {
            true => write!(f, "knob {}", self.value as i64),
            false => write!(f, "knob {:?}", self.value),
        }
    }

    fn infer(&self, _: &(), _: &mut Checker) -> Result<Term, TypeError> {
        Ok(if self.whole { nat_type() } else { num_type(1) })
    }

    fn span(&self) -> Option<Range<usize>> {
        self.hint.span.clone()
    }
}

/// A knob's value as the literal the lexer reads back: `-` before it when negative, a point in a
/// number that is not whole, never an exponent. None for NaN and the infinities, which have no
/// literal.
pub fn literal(value: f32, whole: bool) -> Option<String> {
    if !value.is_finite() {
        return None;
    }
    if whole {
        return Some(format!("{}", value.round() as i64));
    }
    let text = format!("{value}");
    Some(if text.contains('.') {
        text
    } else {
        format!("{text}.0")
    })
}

/// A control with `overrides`' fields over `base`'s.
pub fn merged(base: &Control, overrides: &Control) -> Control {
    Control {
        label: overrides.label.clone().or_else(|| base.label.clone()),
        minimum: overrides.minimum.or(base.minimum),
        maximum: overrides.maximum.or(base.maximum),
        step: overrides.step.or(base.step),
        unit: overrides.unit.clone().or_else(|| base.unit.clone()),
        default: overrides.default.clone().or_else(|| base.default.clone()),
        options: if overrides.options.is_empty() {
            base.options.clone()
        } else {
            overrides.options.clone()
        },
        tooltip: overrides.tooltip.clone().or_else(|| base.tooltip.clone()),
    }
}
