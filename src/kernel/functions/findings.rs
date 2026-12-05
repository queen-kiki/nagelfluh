//! Findings: what the evaluator records about places where an argument did not fit, a lookup
//! missed, or the kernel could not tell (SPEC section 10). A finding is a description; the
//! evaluator records it while running under `recording`, and plain evaluation records nothing.
//! Also what a former tells the evaluator so that it can report (`Applied`, `Looked`). Knows
//! programs' places and the error type; no kind of atom. Over 300 lines: the kinds, what formers
//! tell, the recorder and the reports are one vocabulary.

use std::{
    cell::RefCell,
    collections::{BTreeMap, HashSet},
    sync::Arc,
};

use crate::kernel::{
    alternatives::{AlgebraError, alternatives, from_alternatives, within},
    apply::Fit,
    closure::Closure,
    evaluation::EvalError,
    function_type::dom,
    program::{Place, Program},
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
    /// The count of `nat` is not one number.
    CountNotANumber,
    /// The count of `nat` is a number that is not whole, or negative.
    CountNotWhole,
    /// A count of `nat` above the steps the kernel builds (`MAX_UNROLL`).
    TooManySteps { limit: usize },
    /// The type of the state of `fold` is not stable after widening it once.
    StepWidens,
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
            | FindingKind::Stopped(_) => Severity::Error,
            FindingKind::PartDropped
            | FindingKind::LabelMissingInSome
            | FindingKind::PastTheEndOfSome => Severity::Warning,
            FindingKind::CannotTell | FindingKind::CannotCheck => Severity::Note,
        }
    }
}

/// One finding. `place` is the nearest place around the node it is about, `None` when there
/// is none; `misfit` what did not fit there, for `NothingFits` and `PartDropped`.
#[derive(Debug, Clone, PartialEq)]
pub struct Finding {
    pub place: Option<Place>,
    pub kind: FindingKind,
    pub misfit: Option<Misfit>,
}

/// What a function did not take: the alternatives of its argument it did not take whole, its
/// domain when the kernel can tell it, and where that domain is written, when it is one
/// function's whose domain has a place. `left_is_type` when the misfit is a check's, which runs
/// one level up: `left` is then the type of what was written.
#[derive(Debug, Clone, PartialEq)]
pub struct Misfit {
    pub left: Term,
    pub domain: Option<Term>,
    pub domain_written_at: Option<Place>,
    pub left_is_type: bool,
}

impl Misfit {
    /// Both, for one place reached more than once; what the size bound stops is not added.
    fn merge(self, other: Misfit) -> Misfit {
        let left = sum(&[self.left.clone(), other.left]).unwrap_or(self.left);
        let domain = match (self.domain, other.domain) {
            (Some(one), Some(two)) => sum(&[one.clone(), two]).ok().or(Some(one)),
            (one, two) => one.or(two),
        };
        let same_place = self.domain_written_at == other.domain_written_at;
        Misfit {
            left,
            domain,
            domain_written_at: self.domain_written_at.filter(|_| same_place),
            left_is_type: self.left_is_type,
        }
    }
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

    /// How much of `argument` was taken.
    pub fn fit(&self, argument: &Term) -> Fit {
        if !self.exact {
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
    /// The value at each place, when asked for: of a place reached more than once, the sum of
    /// its values, up to `MAX_SEEN` alternatives.
    seen: Option<BTreeMap<Place, Term>>,
    /// What each function body is also run once on, when it is: so that its places are seen
    /// whether the function is applied or not (`body_wanted`).
    bodies_on: Option<Parameter>,
    /// The bodies run so, by address.
    bodies: HashSet<usize>,
    /// Nesting of such runs: they see, and report nothing.
    seeing_only: u32,
}

/// The values of each place: what a run saw where the program was written.
pub type Seen = BTreeMap<Place, Term>;

/// What a function body run for its places takes as its parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Parameter {
    /// `!`: in a run on values, the places that do not depend on the parameter see their values.
    Nothing,
    /// The type of the parameter, one level below the domain: in a check, the places that do
    /// see their types.
    TypeOfDomain,
}

/// The most alternatives the values of one place are summed to: a place in a function applied
/// often is reached often, and summing each value into a large sum costs more than the preview it
/// is for.
const MAX_SEEN: usize = 32;

thread_local! {
    static RECORDER: RefCell<Option<Recorder>> = const { RefCell::new(None) };
}

/// Runs `work` recording findings; returns its result and the findings, each once per place
/// and kind. An error that stops `work` is itself a finding.
pub(in crate::kernel) fn recording<T>(
    work: impl FnOnce() -> Result<T, EvalError>,
) -> (Option<T>, Vec<Finding>) {
    let (value, findings, _) = recording_with(work, None, None);
    (value, findings)
}

/// `recording`, and the value at each place, each function body also run once on `bodies_on`.
pub(in crate::kernel) fn recording_seen<T>(
    work: impl FnOnce() -> Result<T, EvalError>,
    bodies_on: Parameter,
) -> (Option<T>, Vec<Finding>, Seen) {
    let (value, findings, seen) = recording_with(work, Some(Seen::new()), Some(bodies_on));
    (value, findings, seen.unwrap_or_default())
}

fn recording_with<T>(
    work: impl FnOnce() -> Result<T, EvalError>,
    seen: Option<Seen>,
    bodies_on: Option<Parameter>,
) -> (Option<T>, Vec<Finding>, Option<Seen>) {
    let recorder = Recorder {
        seen,
        bodies_on,
        ..Recorder::default()
    };
    let outer = RECORDER.replace(Some(recorder));
    let result = work();
    let mut recorder = RECORDER.replace(outer).unwrap_or_default();
    match result {
        Ok(value) => (Some(value), recorder.findings, recorder.seen),
        Err(error) => {
            if !recorder.stop_recorded {
                add(&mut recorder, None, FindingKind::Stopped(error), None);
            }
            (None, recorder.findings, recorder.seen)
        }
    }
}

/// What `body` is to be run on for its places: when asked for, and not run yet.
pub(in crate::kernel) fn body_wanted(body: &Arc<Program>) -> Option<Parameter> {
    RECORDER.with_borrow_mut(|recorder| {
        let recorder = recorder.as_mut().filter(|recorder| recorder.quiet == 0)?;
        let parameter = recorder.bodies_on?;
        recorder
            .bodies
            .insert(Arc::as_ptr(body) as usize)
            .then_some(parameter)
    })
}

/// Runs `work` seeing the values of places and reporting nothing.
pub(in crate::kernel) fn seeing_only<T>(work: impl FnOnce() -> T) -> T {
    let change = |by: i64| {
        RECORDER.with_borrow_mut(|recorder| {
            if let Some(recorder) = recorder.as_mut() {
                recorder.seeing_only = (i64::from(recorder.seeing_only) + by) as u32;
            }
        })
    };
    change(1);
    let result = work();
    change(-1);
    result
}

/// Notes `value` as a value of `place`, when the values of places are asked for. The sum with
/// what the place had is made outside the recorder: summing functions may evaluate, which
/// reaches the recorder again.
pub(in crate::kernel) fn see(place: Place, value: &Term) {
    let known = RECORDER.with_borrow_mut(|recorder| {
        let seen = recorder
            .as_mut()
            .filter(|recorder| recorder.quiet == 0)
            .and_then(|recorder| recorder.seen.as_mut())?;
        match seen.get(&place) {
            None => {
                seen.insert(place, value.clone());
                None
            }
            Some(known) if alternatives(known).len() < MAX_SEEN => Some(known.clone()),
            Some(_) => None,
        }
    });
    let Some(both) = known.and_then(|known| sum(&[known, value.clone()]).ok()) else {
        return;
    };
    RECORDER.with_borrow_mut(|recorder| {
        if let Some(seen) = recorder
            .as_mut()
            .and_then(|recorder| recorder.seen.as_mut())
        {
            seen.insert(place, both);
        }
    });
}

/// Whether findings are being recorded here: the evaluator then also goes on past the kernel's
/// limits with larger values instead of failing.
pub(in crate::kernel) fn active() -> bool {
    RECORDER.with_borrow(|recorder| {
        recorder
            .as_ref()
            .is_some_and(|recorder| recorder.quiet == 0)
    })
}

/// Records `kind` at the current place.
pub(in crate::kernel) fn record(kind: FindingKind) {
    record_misfit(kind, None);
}

/// Records `kind` at the current place, with what did not fit.
/// The misfit of a second finding of one place and kind is merged with the first's outside the
/// recorder: merging sums terms, and summing functions may evaluate, which reaches the recorder
/// again.
fn record_misfit(kind: FindingKind, misfit: Option<Misfit>) {
    let earlier = RECORDER.with_borrow_mut(|recorder| {
        let recorder = recorder
            .as_mut()
            .filter(|recorder| recorder.quiet == 0 && recorder.seeing_only == 0)?;
        let place = recorder.place;
        let found = recorder
            .findings
            .iter_mut()
            .find(|f| f.place == place && f.kind == kind);
        Some(found.and_then(|found| found.misfit.take()))
    });
    let Some(earlier) = earlier else {
        return;
    };
    let misfit = match (earlier, misfit) {
        (Some(one), Some(two)) => Some(one.merge(two)),
        (one, two) => one.or(two),
    };
    RECORDER.with_borrow_mut(|recorder| {
        if let Some(recorder) = recorder.as_mut() {
            let place = recorder.place;
            add(recorder, place, kind, misfit);
        }
    });
}

/// One finding per place and kind: a second one takes the misfit given, merged already.
fn add(recorder: &mut Recorder, place: Option<Place>, kind: FindingKind, misfit: Option<Misfit>) {
    let found = recorder
        .findings
        .iter_mut()
        .find(|f| f.place == place && f.kind == kind);
    match found {
        Some(found) => found.misfit = misfit.or(found.misfit.take()),
        None => recorder.findings.push(Finding {
            place,
            kind,
            misfit,
        }),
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
        RECORDER.with_borrow_mut(|recorder| {
            let reports =
                |recorder: &&mut Recorder| recorder.quiet == 0 && recorder.seeing_only == 0;
            if let Some(recorder) = recorder
                .as_mut()
                .filter(reports)
                .filter(|recorder| !recorder.stop_recorded)
            {
                recorder.stop_recorded = true;
                add(recorder, place, FindingKind::Stopped(error.clone()), None);
            }
        });
    }
    result
}

fn swap_place(place: Option<Place>) -> Option<Place> {
    RECORDER.with_borrow_mut(|recorder| match recorder.as_mut() {
        Some(recorder) => std::mem::replace(&mut recorder.place, place),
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
        RECORDER.with_borrow_mut(|recorder| {
            if let Some(recorder) = recorder.as_mut() {
                recorder.quiet = (i64::from(recorder.quiet) + by) as u32;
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
        Fit::Nothing => record_misfit(
            FindingKind::NothingFits,
            Some(misfit(function, argument.clone())),
        ),
        Fit::Part => record_misfit(
            FindingKind::PartDropped,
            Some(misfit(function, not_taken(argument, &applied.taken))),
        ),
        Fit::Unknown => record(FindingKind::CannotTell),
    }
}

fn misfit(function: &Term, left: Term) -> Misfit {
    let written_at = match alternatives(function).as_slice() {
        [word] => match word.as_slice() {
            [atom] => atom
                .get::<Closure>()
                .and_then(|(c, ())| c.domain_written_at.0),
            _ => None,
        },
        _ => None,
    };
    Misfit {
        left,
        domain: dom(function).ok(),
        domain_written_at: written_at,
        left_is_type: false,
    }
}

/// The alternatives of `argument` not within `taken`.
fn not_taken(argument: &Term, taken: &Term) -> Term {
    let words = alternatives(argument)
        .into_iter()
        .filter(|word| !within(&from_alternatives(vec![word.clone()]), taken))
        .collect();
    from_alternatives(words)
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
