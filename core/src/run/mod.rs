//! Running a program (Lean: `Eval`, `Apply`, `Run`, `Res`, `Drops`): `run` on the values of its
//! givens, `check` one level up on their types. Both are one evaluator; a check differs only in
//! that its givens are bounded. Here: the entry points and the rule of each former.
//! Application is `apply.rs`, `fold` is `fold.rs`, the places where a value can be dropped
//! `sites.rs`.

mod apply;
mod fold;
mod sites;

use std::sync::Arc;

use crate::{
    data::{Data, DataError},
    deep::deep,
    findings::{Finding, FindingKind, Misfit},
    program::{Place, Program},
    value::{Closure, Environment, Value, fit, lost},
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
}

/// The result of a run or a check: the value, and what was dropped on the way.
#[derive(PartialEq, Clone, Debug)]
pub struct Outcome {
    pub value: Value,
    pub findings: Vec<Finding>,
}

/// Runs `program` on its givens, outermost first: `Variable(0)` is the last.
pub fn run(program: &Program, givens: &[Value]) -> Result<Outcome, EvalError> {
    let environment = givens.iter().fold(Environment::default(), |rest, given| {
        rest.with(given.clone())
    });
    let mut runner = Runner::default();
    let value = runner.eval(program, &environment)?;
    Ok(Outcome {
        value,
        findings: runner.findings,
    })
}

/// Checks `program` against the types of its givens: runs it one level up, each given some
/// value within its type. With no finding, no run on values of these types has one, and the
/// value bounds the lift of every such run's (Lean: `check_one_level_up`).
pub fn check(program: &Program, types: &[Data]) -> Result<Outcome, EvalError> {
    let givens: Vec<Value> = types.iter().cloned().map(Value::within).collect();
    run(&program.shifted(1), &givens)
}

/// One run: what it has found, where it is, how far it has come.
#[derive(Default)]
pub(crate) struct Runner {
    findings: Vec<Finding>,
    place: Option<Place>,
    steps: usize,
    /// The folds of recursive types under way (`fold.rs`).
    folding: Vec<fold::Folding>,
}

impl Runner {
    fn found(&mut self, kind: FindingKind, misfit: Option<Misfit>) {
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
        deep(|| self.former(program, environment))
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
            Program::Fit { value, to } => {
                let (value, to) = (self.eval(value, environment)?, self.eval(to, environment)?);
                if lost(&to, &value)? {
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
                let mut known = true;
                for argument in arguments {
                    let argument = self.eval(argument, environment)?;
                    let (argument, exactly) = self.data_of(&argument);
                    data.push(argument.shifted(-level));
                    known &= exactly;
                }
                Ok(Value::Data {
                    data: operator.0.apply(&data)?.shifted(*level),
                    known,
                })
            }
            Program::Recursive(description) => {
                let (variable, itself) = Data::variable();
                let described = self.eval(description, &environment.with(Value::known(itself)))?;
                let (description, known) = self.data_of(&described);
                Ok(Value::Data {
                    data: Data::recursive(variable, &description)?,
                    known,
                })
            }
            Program::Define { value, body } => {
                let value = self.eval(value, environment)?;
                self.eval(body, &environment.with(value))
            }
            Program::Lambda { domain, body } => Ok(Value::Closure(Arc::new(Closure {
                domain: self.eval(domain, environment)?,
                body: body.clone(),
                environment: environment.clone(),
            }))),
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
                value
            }
        }
    }
}
