//! Findings: what the evaluator records about places where an argument did not fit, a lookup
//! missed, or the kernel could not tell (SPEC section 10). A finding is a description; the
//! evaluator records it while running under `recording`, and plain evaluation records nothing.
//! Also what a former tells the evaluator so that it can report (`Applied`, `Looked`). Knows
//! programs' places and the error type; no kind of atom. Over 300 lines: the kinds, what formers
//! tell, the recorder and the reports are one vocabulary.

use std::cell::RefCell;

use crate::kernel::{
    alternatives::{AlgebraError, alternatives, within},
    apply::Fit,
    evaluation::EvalError,
    fitting::Part,
    hole::Hole,
    program::Place,
    sum::{nothing, sum},
    term::Term,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Severity {
    Note,
    Warning,
    Error,
}

#[derive(Debug, Clone, PartialEq)]
pub enum FindingKind {
    /// No alternative of the argument fits the function.
    NothingFits,
    /// Some of the argument does not fit and is dropped.
    PartDropped,
    /// The kernel could not compute the part that fits.
    CannotTell,
    /// The thing applied has no function in it.
    NotAFunction,
    /// No cut of the argument fits a tuple of functions.
    NoCut,
    /// The label is missing in every alternative.
    LabelMissing,
    /// The label is missing in some alternatives.
    LabelMissingInSome,
    /// The projection is past the end of every alternative.
    PastTheEnd,
    /// The projection is past the end of some alternatives.
    PastTheEndOfSome,
    /// The atoms of a builtin's arguments are on more than one level.
    MixedLevels,
    /// A builtin takes no arguments of these widths.
    WrongWidths { name: String, widths: Vec<usize> },
    /// The count of `iterate` is not a number.
    CountNotANumber,
    /// The count of `iterate` is a number that is not whole, or negative.
    CountNotWhole,
    /// A known count of `iterate` above the steps the kernel unrolls.
    TooManySteps { limit: usize },
    /// The type of the state of `iterate` is not stable after widening it once.
    StepWidens,
    /// The state of a loop holds something other than numbers, boxes and labels.
    LoopStateNotNumbers,
    /// A step of a loop changes the shape of its state.
    LoopShapeChanges,
    /// A filter's parameter that depends on an input: it must be known before the program runs.
    ParameterNotKnown,
    /// A filter's parameter, its time or its signal's value is not one number.
    NotOneNumber,
    /// A hole, and the domain it met: what is expected of it.
    HoleExpects { expected: Term },
    /// A limit of the kernel, not a fault of the program; evaluation went on with a larger
    /// result.
    CannotCheck,
    /// Evaluation stopped with this error: the budget, the size bound, an unbound variable.
    Stopped(EvalError),
}

impl FindingKind {
    pub fn severity(&self) -> Severity {
        match self {
            FindingKind::NothingFits
            | FindingKind::NotAFunction
            | FindingKind::NoCut
            | FindingKind::LabelMissing
            | FindingKind::PastTheEnd
            | FindingKind::MixedLevels
            | FindingKind::WrongWidths { .. }
            | FindingKind::CountNotANumber
            | FindingKind::CountNotWhole
            | FindingKind::TooManySteps { .. }
            | FindingKind::StepWidens
            | FindingKind::LoopStateNotNumbers
            | FindingKind::LoopShapeChanges
            | FindingKind::ParameterNotKnown
            | FindingKind::NotOneNumber
            | FindingKind::Stopped(_) => Severity::Error,
            FindingKind::PartDropped
            | FindingKind::LabelMissingInSome
            | FindingKind::PastTheEndOfSome => Severity::Warning,
            FindingKind::CannotTell
            | FindingKind::CannotCheck
            | FindingKind::HoleExpects { .. } => Severity::Note,
        }
    }
}

/// One finding. `place` is the nearest place around the node it is about, `None` when there
/// is none.
#[derive(Debug, Clone, PartialEq)]
pub struct Finding {
    pub place: Option<Place>,
    pub kind: FindingKind,
}

impl Finding {
    pub fn severity(&self) -> Severity {
        self.kind.severity()
    }
}

/// What applying a function told: its value, the part of the argument some alternative of the
/// function took, whether that part is exact, whether any alternative is a function (or `()`),
/// whether every function among them is a tuple, and whether the kernel hit a limit and went on
/// with a larger value.
pub(in crate::kernel) struct Applied {
    pub value: Term,
    pub taken: Term,
    pub exact: bool,
    pub any_function: bool,
    pub only_tuples: bool,
    pub limited: bool,
}

impl Applied {
    /// One function that took `taken` and gave `value`.
    pub fn taking(value: Term, taken: Term, exact: bool) -> Applied {
        Applied {
            value,
            taken,
            exact,
            any_function: true,
            only_tuples: false,
            limited: false,
        }
    }

    /// An atom that is not a function, or the start of a sum: `!`, taking nothing.
    pub fn not_a_function() -> Applied {
        Applied {
            value: nothing(),
            taken: nothing(),
            exact: true,
            any_function: false,
            only_tuples: true,
            limited: false,
        }
    }

    /// Two alternatives of a function position together.
    pub fn merge(self, other: Applied) -> Result<Applied, AlgebraError> {
        Ok(Applied {
            value: sum(&[self.value, other.value])?,
            taken: sum(&[self.taken, other.taken])?,
            exact: self.exact && other.exact,
            any_function: self.any_function || other.any_function,
            only_tuples: self.only_tuples && other.only_tuples,
            limited: self.limited || other.limited,
        })
    }

    /// How much of `argument` was taken; a hole fits whatever it was taken as.
    pub fn fit(&self, argument: &Term) -> Fit {
        if is_hole(argument) {
            Fit::All
        } else if !self.exact {
            Fit::Unknown
        } else if self.taken == nothing() && *argument != nothing() {
            Fit::Nothing
        } else if within(argument, &self.taken) {
            Fit::All
        } else {
            Fit::Part
        }
    }
}

fn is_hole(term: &Term) -> bool {
    match alternatives(term).as_slice() {
        [word] => matches!(word.as_slice(), [atom] if atom.get::<Hole>().is_some()),
        _ => false,
    }
}

/// What a projection or label lookup told: its value, how many alternatives of its input had
/// nothing there, how many there were, and whether it met a universe and went on with a larger
/// value.
pub(in crate::kernel) struct Looked {
    pub value: Term,
    pub missing: usize,
    pub alternatives: usize,
    pub limited: bool,
}

#[derive(Default)]
struct Recorder {
    findings: Vec<Finding>,
    place: Option<Place>,
    /// Nesting of `quietly`: evaluations the kernel makes for itself (deciding `within` on
    /// functions) are not the program's and report nothing.
    quiet: u32,
    /// Whether the error now travelling up has been recorded at its place.
    stop_recorded: bool,
}

thread_local! {
    static RECORDER: RefCell<Option<Recorder>> = const { RefCell::new(None) };
}

/// Runs `work` recording findings; returns its result and the findings, each once per place
/// and kind. An error that stops `work` is itself a finding.
pub(in crate::kernel) fn recording<T>(
    work: impl FnOnce() -> Result<T, EvalError>,
) -> (Option<T>, Vec<Finding>) {
    let outer = RECORDER.replace(Some(Recorder::default()));
    let result = work();
    let mut recorder = RECORDER.replace(outer).unwrap_or_default();
    match result {
        Ok(value) => (Some(value), recorder.findings),
        Err(error) => {
            if !recorder.stop_recorded {
                add(&mut recorder, None, FindingKind::Stopped(error));
            }
            (None, recorder.findings)
        }
    }
}

/// Whether findings are being recorded here: the evaluator then also goes on past the kernel's
/// limits with larger values instead of failing.
pub(in crate::kernel) fn active() -> bool {
    RECORDER.with_borrow(|r| r.as_ref().is_some_and(|r| r.quiet == 0))
}

/// Records `kind` at the current place.
pub(in crate::kernel) fn record(kind: FindingKind) {
    RECORDER.with_borrow_mut(|r| {
        if let Some(r) = r.as_mut().filter(|r| r.quiet == 0) {
            let place = r.place;
            add(r, place, kind);
        }
    });
}

/// Records `kind` at `place`, wherever evaluation is.
pub(in crate::kernel) fn record_at(place: Place, kind: FindingKind) {
    RECORDER.with_borrow_mut(|r| {
        if let Some(r) = r.as_mut().filter(|r| r.quiet == 0) {
            add(r, Some(place), kind);
        }
    });
}

fn add(recorder: &mut Recorder, place: Option<Place>, kind: FindingKind) {
    let finding = Finding { place, kind };
    if !recorder.findings.contains(&finding) {
        recorder.findings.push(finding);
    }
}

/// Runs `work` with `place` as the current place. An error that stops it is recorded here,
/// unless a nearer place recorded it.
pub(in crate::kernel) fn at_place<T>(
    place: Option<Place>,
    work: impl FnOnce() -> Result<T, EvalError>,
) -> Result<T, EvalError> {
    let outer = swap_place(place);
    let result = work();
    swap_place(outer);
    if let Err(error) = &result {
        RECORDER.with_borrow_mut(|r| {
            if let Some(r) = r.as_mut().filter(|r| r.quiet == 0 && !r.stop_recorded) {
                r.stop_recorded = true;
                add(r, place, FindingKind::Stopped(error.clone()));
            }
        });
    }
    result
}

fn swap_place(place: Option<Place>) -> Option<Place> {
    RECORDER.with_borrow_mut(|r| match r.as_mut() {
        Some(r) => std::mem::replace(&mut r.place, place),
        None => None,
    })
}

/// Runs `work`, the body of a function being applied, with no place: its findings belong to
/// the places inside it.
pub(in crate::kernel) fn in_body<T>(work: impl FnOnce() -> T) -> T {
    let outer = swap_place(None);
    let result = work();
    swap_place(outer);
    result
}

/// Runs `work`, an evaluation the kernel makes for itself, without recording.
pub(in crate::kernel) fn quietly<T>(work: impl FnOnce() -> T) -> T {
    let change = |by: i64| {
        RECORDER.with_borrow_mut(|r| {
            if let Some(r) = r.as_mut() {
                r.quiet = (i64::from(r.quiet) + by) as u32;
            }
        })
    };
    change(1);
    let result = work();
    change(-1);
    result
}

/// Reports an application of `function` to `argument` at the current place; nothing when
/// either is `!`.
pub(in crate::kernel) fn report_application(function: &Term, argument: &Term, applied: &Applied) {
    if *function == nothing() || *argument == nothing() {
        return;
    }
    if applied.limited {
        record(FindingKind::CannotCheck);
    }
    if !applied.any_function {
        return record(FindingKind::NotAFunction);
    }
    match applied.fit(argument) {
        Fit::All => {}
        Fit::Nothing if applied.only_tuples => record(FindingKind::NoCut),
        Fit::Nothing => record(FindingKind::NothingFits),
        Fit::Part => record(FindingKind::PartDropped),
        Fit::Unknown => record(FindingKind::CannotTell),
    }
}

/// Reports an ascription of `term` whose fitting part is `fitting` at the current place: nothing
/// fitting is an error, a part dropped is what an ascription is for; nothing when `term` is `!`.
pub(in crate::kernel) fn report_ascription(term: &Term, fitting: &Part) {
    if *term == nothing() {
        return;
    }
    if !fitting.exact {
        record(FindingKind::CannotTell);
    } else if fitting.term == nothing() {
        record(FindingKind::NothingFits);
    }
}

/// Reports a projection (`label` false) or label lookup at the current place.
pub(in crate::kernel) fn report_lookup(looked: &Looked, label: bool) {
    if looked.limited {
        record(FindingKind::CannotCheck);
    }
    let (all, some) = match label {
        true => (FindingKind::LabelMissing, FindingKind::LabelMissingInSome),
        false => (FindingKind::PastTheEnd, FindingKind::PastTheEndOfSome),
    };
    if looked.missing == 0 {
        return;
    }
    record(if looked.missing == looked.alternatives {
        all
    } else {
        some
    });
}
