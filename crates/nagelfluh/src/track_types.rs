//! The types of what the analysis of a track gives: `Sound` (the samples), `Spectra` (the
//! short-time spectra), `Curve n` (a feature of n values per frame) and `Events` (onsets and
//! beats). Formation only: no operations produce or read them yet.

use std::fmt::{self, Formatter};

use crate::kernel::{Checker, Symbol, Term, TypeError, nat_type, type_sort};

/// One of the track types without arguments, by its name in the source.
#[derive(PartialEq, Clone, Copy, Debug)]
pub enum TrackType {
    Sound,
    Spectra,
    Events,
}

impl Symbol for TrackType {
    type Children = ();

    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }

    fn infer(&self, _: &(), _: &mut Checker) -> Result<Term, TypeError> {
        Ok(type_sort())
    }
}

/// `Curve n`. Child: the width, a `Nat`.
#[derive(PartialEq, Clone, Debug)]
pub struct CurveType;

impl Symbol for CurveType {
    type Children = [Term; 1];

    fn display(&self, [width]: &[Term; 1], f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "Curve {width}")
    }

    fn infer(&self, [width]: &[Term; 1], cx: &mut Checker) -> Result<Term, TypeError> {
        cx.check(width, &nat_type())?;
        Ok(type_sort())
    }
}
