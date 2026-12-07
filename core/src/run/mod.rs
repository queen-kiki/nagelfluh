//! Running a program [24], [25]: `run` on the values of its givens, `check` one level up on
//! their types. Both are one evaluator; a check differs only in that its givens are bounded.
//! A run can be stopped from another thread through a `Stop`. Here: the entry points and the
//! rule of each former. Application is `apply.rs`, `fold` is `fold.rs`, the places where a
//! value can be dropped `sites.rs`. Over 300 lines: the entry points and one arm per former.

mod apply;
mod contract;
mod fold;
mod sites;

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
};

use crate::{
    data::{Data, DataError},
    deep::deep,
    findings::{Finding, FindingKind, Misfit},
    program::{Place, Program, Written},
    value::{Closure, Environment, Value, fit, met},
};

/// The most formers one run works through. Every run ends; this bounds how long a host waits.
pub const MAX_STEPS: usize = 10_000_000;

/// What stops a run.
#[derive(Clone, PartialEq, Debug, thiserror::Error)]
pub enum EvalError {
    #[error(transparent)]
    Data(#[from] DataError),
    #[error("variable {index} is not bound")]
    Unbound { index: usize },
    #[error("more than {limit} steps")]
    TooManySteps { limit: usize },
    #[error("stopped")]
    Stopped,
}

/// What stops a run from outside it: shared with the run, set from anywhere. A run that sees
/// it set ends with `EvalError::Stopped` within `STOP_EVERY` steps.
#[derive(Clone, Default, Debug)]
pub struct Stop(Arc<AtomicBool>);

impl Stop {
    pub fn new() -> Stop {
        Stop::default()
    }

    /// Asks every run sharing this to stop.
    pub fn stop(&self) {
        self.0.store(true, Ordering::Relaxed);
    }

    pub fn is_stopped(&self) -> bool {
        self.0.load(Ordering::Relaxed)
    }
}

/// How many steps a run takes between two looks at its `Stop`: often enough to stop at once
/// for a person, rarely enough to cost nothing.
const STOP_EVERY: usize = 4096;

/// The result of a run or a check: the value, and what was dropped on the way.
#[derive(PartialEq, Clone, Debug)]
pub struct Outcome {
    pub value: Value,
    pub findings: Vec<Finding>,
}

/// What a check is given for a variable [20.10].
#[derive(PartialEq, Clone, Debug)]
pub enum Given {
    /// Its value: the check keeps it known.
    Value(Value),
    /// Its type: the check knows it as some value of that type.
    Type(Value),
}

/// The value each place had: the alternatives of all the times it was reached.
pub type Seen = BTreeMap<Place, Value>;

/// Runs `program` on its givens, outermost first: `Variable(0)` is the last.
pub fn run(program: &Program, givens: &[Value]) -> Result<Outcome, EvalError> {
    Ok(Runner::default().whole(program, givens)?.0)
}

/// `run`, and the value at each place.
pub fn run_seen(program: &Program, givens: &[Value]) -> Result<(Outcome, Seen), EvalError> {
    Runner::seeing(false).whole(program, givens)
}

/// Checks `program`: runs it one level up, each given its value one level up or some value of
/// its type. With no finding, no run on values of these types has one, and the value bounds
/// the lift of every such run's [28.6].
pub fn check(program: &Program, givens: &[Given]) -> Result<Outcome, EvalError> {
    Ok(Runner::checking(Runner::default())
        .whole(&program.shifted(1), &one_level_up(givens)?)?
        .0)
}

/// `run`, ended by `stop`.
pub fn run_until(program: &Program, givens: &[Value], stop: &Stop) -> Result<Outcome, EvalError> {
    let runner = Runner {
        stop: Some(stop.clone()),
        ..Runner::default()
    };
    Ok(runner.whole(program, givens)?.0)
}

/// `check`, ended by `stop`.
pub fn check_until(program: &Program, givens: &[Given], stop: &Stop) -> Result<Outcome, EvalError> {
    let runner = Runner {
        stop: Some(stop.clone()),
        ..Runner::default()
    };
    Ok(Runner::checking(runner)
        .whole(&program.shifted(1), &one_level_up(givens)?)?
        .0)
}

/// `check_seen`, ended by `stop`.
pub fn check_seen_until(
    program: &Program,
    givens: &[Given],
    stop: &Stop,
) -> Result<(Outcome, Seen), EvalError> {
    let runner = Runner {
        stop: Some(stop.clone()),
        ..Runner::seeing(true)
    };
    Runner::checking(runner).whole(&program.shifted(1), &one_level_up(givens)?)
}

/// `check`, and the value at each place. A function is also looked into where it is made, on
/// some value of its domain, so that the places in it are seen; what that finds is not kept.
pub fn check_seen(program: &Program, givens: &[Given]) -> Result<(Outcome, Seen), EvalError> {
    Runner::checking(Runner::seeing(true)).whole(&program.shifted(1), &one_level_up(givens)?)
}

fn one_level_up(givens: &[Given]) -> Result<Vec<Value>, EvalError> {
    let given = |given: &Given| match given {
        Given::Value(value) => Ok(value.shifted(1)),
        Given::Type(type_of) => Ok(type_of.bounded()?),
    };
    givens.iter().map(given).collect()
}

/// One run: what it has found, where it is, how far it has come.
#[derive(Default)]
pub(crate) struct Runner {
    findings: Vec<Finding>,
    place: Option<Place>,
    steps: usize,
    /// The folds of recursive types under way (`fold.rs`).
    folding: Vec<fold::Folding>,
    /// The value at each place, when the run keeps them.
    seen: Option<Seen>,
    /// The bodies looked into where their function is made, by address; `None` when the run
    /// does not look into functions.
    looked_into: Option<BTreeSet<usize>>,
    /// How many looks into a function the run is inside: findings there are not kept.
    looking: usize,
    /// How many times the run is asking whether a function fits a function type
    /// (`contract.rs`): what is dropped there is counted, not kept, and no place is seen.
    asking: usize,
    /// How many drops the run has met, kept or not.
    drops: usize,
    /// The closures fitted at function types so far, and whether they fitted.
    settled: Vec<contract::Settled>,
    /// Whether this is a check: a function is then checked where it is written.
    checking: bool,
    /// What stops the run from outside, when anything can.
    stop: Option<Stop>,
}

impl Runner {
    /// The runner as a check.
    fn checking(runner: Runner) -> Runner {
        Runner {
            checking: true,
            ..runner
        }
    }

    /// A run that keeps the value at each place, and looks into functions when asked.
    fn seeing(into_functions: bool) -> Runner {
        Runner {
            seen: Some(Seen::new()),
            looked_into: into_functions.then(BTreeSet::new),
            ..Runner::default()
        }
    }

    fn whole(mut self, program: &Program, givens: &[Value]) -> Result<(Outcome, Seen), EvalError> {
        let environment = givens.iter().fold(Environment::default(), |rest, given| {
            rest.with(given.clone())
        });
        let value = self.eval(program, &environment)?;
        let outcome = Outcome {
            value,
            findings: self.findings,
        };
        Ok((outcome, self.seen.unwrap_or_default()))
    }

    fn found(&mut self, kind: FindingKind, misfit: Option<Misfit>) {
        self.drops += 1;
        if self.looking > 0 || self.asking > 0 {
            return;
        }
        let finding = Finding {
            kind,
            place: self.place,
            misfit,
        };
        if !self.findings.contains(&finding) {
            self.findings.push(finding);
        }
    }

    fn eval(&mut self, program: &Program, environment: &Environment) -> Result<Value, EvalError> {
        self.steps += 1;
        if self.steps > MAX_STEPS {
            return Err(EvalError::TooManySteps { limit: MAX_STEPS });
        }
        let looks = self.steps.is_multiple_of(STOP_EVERY);
        if looks && self.stop.as_ref().is_some_and(Stop::is_stopped) {
            return Err(EvalError::Stopped);
        }
        let before = self.drops;
        let value = deep(|| self.former(program, environment))?;
        // `!` is failure: a value that is nothing, or cannot be shown to be something, is a
        // type error where it arises. What is inside has said so already if it dropped.
        // A type still being described cannot be asked yet; it is not nothing.
        if self.drops == before && !value.is_present().unwrap_or(true) {
            self.found(FindingKind::Nothing, None);
        }
        Ok(value)
    }

    /// The rule of each former. Over 60 lines: one arm per former, each its whole rule.
    fn former(&mut self, program: &Program, environment: &Environment) -> Result<Value, EvalError> {
        match program {
            Program::Variable(index) => environment
                .lookup(*index)
                .cloned()
                .ok_or(EvalError::Unbound { index: *index }),
            Program::Constant(data) => Ok(Value::known(data.clone())),
            Program::Tuple(first, second) => {
                let first = self.eval(first, environment)?;
                Ok(first.tuple(self.eval(second, environment)?)?)
            }
            Program::Sum(first, second) => {
                let first = self.eval(first, environment)?;
                Ok(first.sum(self.eval(second, environment)?))
            }
            Program::Meet(first, second) => {
                let first = self.eval(first, environment)?;
                Ok(met(&self.eval(second, environment)?, &first)?)
            }
            Program::Fit { value, to } => {
                let (value, to) = (self.eval(value, environment)?, self.eval(to, environment)?);
                if self.unfit(&to, &value)? {
                    self.found(
                        FindingKind::DoesNotFit,
                        Some(Misfit {
                            value: value.clone(),
                            to: to.clone(),
                        }),
                    );
                }
                Ok(fit(&to, &value)?)
            }
            Program::Boxed { label, content } => {
                Ok(self.eval(content, environment)?.boxed(label.clone()))
            }
            Program::Unbox { label, of } => {
                let of = self.eval(of, environment)?;
                self.opened(&of, label)
            }
            Program::Get { label, of } => {
                let of = self.eval(of, environment)?;
                self.read(&of, &Some(label.clone()))
            }
            Program::Project { index, of } => {
                let of = self.eval(of, environment)?;
                self.projected(&of, *index)
            }
            Program::Many(of) => {
                let of = self.eval(of, environment)?;
                let (atoms, known) = self.data_of(&of);
                Ok(Value::Data {
                    data: atoms.many()?,
                    known,
                })
            }
            Program::Moved { by, of } => Ok(self.eval(of, environment)?.shifted(*by)),
            Program::Operate {
                operator,
                level,
                arguments,
            } => {
                let mut data = Vec::new();
                let (mut known, mut something) = (true, true);
                for argument in arguments {
                    let argument = self.eval(argument, environment)?;
                    something &= argument.data_present()?;
                    let (argument, exactly) = self.data_of(&argument);
                    data.push(argument.shifted(-level));
                    known &= exactly;
                }
                let takes_all = operator.0.takes_all(&data)?;
                if !takes_all {
                    self.found(FindingKind::ArgumentDropped, None);
                }
                let result = operator.0.apply(&data)?.shifted(*level);
                // Known arguments give a known result; else something, when the operation
                // has a result for all it may be given and is given something [22.9].
                Ok(if known {
                    Value::known(result)
                } else if takes_all && something {
                    Value::within(result)
                } else {
                    Value::within(result).or_nothing()
                })
            }
            Program::Recursive { name, description } => {
                let (variable, itself) = Data::variable();
                let inside = environment.with_named(name, Value::known(itself));
                let described = self.eval(description, &inside)?;
                let (description, known) = self.data_of(&described);
                Ok(Value::Data {
                    data: Data::recursive(variable, &description)?,
                    known,
                })
            }
            Program::Define { name, value, body } => {
                let value = self.eval(value, environment)?;
                self.eval(body, &environment.with_named(name, value))
            }
            Program::Lambda {
                parameter,
                domain,
                body,
            } => {
                let closure = Closure {
                    parameter: Written(parameter.0.clone()),
                    domain: self.eval(domain, environment)?,
                    body: body.clone(),
                    environment: environment.clone(),
                };
                self.look_into(&closure);
                self.written(&closure)?;
                Ok(Value::Closure(Arc::new(closure)))
            }
            Program::Arrow { from, to } => Ok(Value::Arrow {
                from: Arc::new(self.eval(from, environment)?),
                to: Arc::new(self.eval(to, environment)?),
            }),
            Program::Apply { function, argument } => {
                let function = self.eval(function, environment)?;
                let argument = self.eval(argument, environment)?;
                self.applied(&function, &argument)
            }
            Program::Fold { function, of } => {
                let function = self.eval(function, environment)?;
                let of = self.eval(of, environment)?;
                self.folded(&function, &of)
            }
            Program::At(place, inside) => {
                let outside = self.place.replace(place.0);
                let value = self.eval(inside, environment);
                self.place = outside;
                if let (Ok(value), Some(seen), 0) = (&value, &mut self.seen, self.asking) {
                    let so_far = seen.remove(&place.0);
                    let all =
                        so_far.map_or_else(|| value.clone(), |so_far| so_far.sum(value.clone()));
                    seen.insert(place.0, all);
                }
                value
            }
        }
    }

    /// In a check a function is checked where it is written, as a program whose given is its
    /// parameter: its body runs on something of its domain, and what that finds is kept. A
    /// function whose domain is not known exactly there is checked where it is made with one
    /// that is.
    fn written(&mut self, closure: &Closure) -> Result<(), EvalError> {
        if !self.checking || !closure.domain.is_known() {
            return Ok(());
        }
        // A function that takes anything says nothing of what it is for: it is checked at
        // each use. A function that is one operation of the host is that operation, which
        // says at each use what it does not take.
        let anything = closure.domain.data_part().is_anything()? && !closure.domain.has_function();
        if anything || matches!(*closure.body, Program::Operate { .. }) {
            return Ok(());
        }
        let parameter = closure.domain.bounded()?;
        if !parameter.is_present()? {
            return Ok(());
        }
        let inside = closure
            .environment
            .with_named(&closure.parameter, parameter);
        let place = self.place;
        let checked = self.eval(&closure.body, &inside);
        self.place = place;
        checked.map(|_| ())
    }

    /// Runs the body of a function just made on some value of its domain, once per body, so
    /// that the places in it are seen. Nothing it finds is kept, and a body that cannot be run
    /// so is left unseen.
    fn look_into(&mut self, closure: &Closure) {
        let address = Arc::as_ptr(&closure.body) as usize;
        let first_time = self
            .looked_into
            .as_mut()
            .is_some_and(|looked_into| looked_into.insert(address));
        if !first_time {
            return;
        }
        let Ok(parameter) = closure.domain.bounded() else {
            return;
        };
        self.looking += 1;
        let inside = closure
            .environment
            .with_named(&closure.parameter, parameter);
        let _ = self.eval(&closure.body, &inside);
        self.looking -= 1;
    }
}
