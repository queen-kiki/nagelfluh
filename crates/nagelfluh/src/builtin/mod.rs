//! The constants of modules, as the kernel computes with them: one symbol, `Prim`, over any
//! module's `Constant`. A `Prim` node fires when its children are numbers (folding, with the
//! constant's fold or frame realisation), distributes over tuples when the constant is
//! component-wise, and stays stuck otherwise. Its typing is the constant's: the computed rule, or
//! its declared parameter and result types. Knows the kernel and the glue crate, no module.

use std::{
    fmt::{self, Debug, Formatter},
    ops::Range,
    sync::Arc,
};

use nagelfluh_module::{Constant, Type, Value, Width};

use crate::{
    kernel::{
        AppliedTyping, Checker, Float, Hint, Int, Lam, LamOf, Param, Poly, Symbol, Term, Tup,
        TypeError,
    },
    module_types::Bridge,
};

/// A module's constant with its name, as the kernel uses it.
pub struct Builtin {
    pub name: String,
    pub constant: Constant,
}

impl Debug for Builtin {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.name)
    }
}

/// Why the arguments of a builtin do not fit it.
#[derive(Debug, Clone, PartialEq)]
pub struct Mismatch {
    pub widths: Vec<usize>,
}

impl Builtin {
    pub fn new(name: &str, constant: Constant) -> Arc<Builtin> {
        Arc::new(Builtin {
            name: name.to_owned(),
            constant,
        })
    }

    pub fn arity(&self) -> usize {
        self.constant.parameters.len()
    }

    pub fn is_componentwise(&self) -> bool {
        self.constant.componentwise
    }

    /// The WGSL expression, `{0}`, `{1}`, .. for the arguments, if it has one.
    pub fn wgsl(&self) -> Option<&str> {
        self.constant
            .realisations
            .pixel
            .as_ref()
            .map(|w| w.expression.as_str())
    }

    /// WGSL it needs emitted once before the scene's function.
    pub fn wgsl_helper(&self) -> Option<&str> {
        self.constant
            .realisations
            .pixel
            .as_ref()
            .and_then(|w| w.helper.as_deref())
    }

    /// The result type for argument types: the computed rule, or the declared types.
    pub fn result_type(&self, types: &[Type]) -> Result<Type, String> {
        if let Some(typing) = &self.constant.typing {
            return typing(types).map_err(|e| e.expected);
        }
        let declared = self.constant.parameters.iter().map(|p| &p.ty);
        if types.len() == self.arity() && declared.zip(types).all(|(d, t)| d == t) {
            return Ok(self.constant.result.clone());
        }
        Err(format!("{} takes other arguments", self.name))
    }

    /// The number of components of the result, given those of the arguments.
    pub fn result_width(&self, widths: &[usize]) -> Result<usize, Mismatch> {
        let types: Vec<Type> = widths.iter().map(|&w| Type::num(w as u32)).collect();
        match self.result_type(&types) {
            Ok(Type::Num(Width::Literal(w))) => Ok(w as usize),
            Ok(Type::Nat | Type::Bool) => Ok(1),
            _ => Err(Mismatch {
                widths: widths.to_vec(),
            }),
        }
    }

    /// Computes the builtin on numbers, with its frame realisation (or its fold): the one
    /// evaluation used for folding and on the CPU.
    pub fn apply(&self, arguments: &[&[f32]]) -> Result<Vec<f32>, Mismatch> {
        let mismatch = || Mismatch {
            widths: arguments.iter().map(|a| a.len()).collect(),
        };
        let realisations = &self.constant.realisations;
        let compute = realisations
            .frame
            .as_ref()
            .or(realisations.fold.as_ref())
            .ok_or_else(mismatch)?;
        let values: Vec<Value> = arguments
            .iter()
            .map(|a| Value::Number(a.to_vec()))
            .collect();
        match compute(&values).map_err(|_| mismatch())? {
            Value::Number(result) => Ok(result),
            Value::Nat(n) => Ok(vec![n as f32]),
            Value::Bool(b) => Ok(vec![if b { 1.0 } else { 0.0 }]),
            _ => Err(mismatch()),
        }
    }

    /// Computes the builtin on module values (numbers and handles) with its frame realisation.
    pub fn apply_values(&self, arguments: &[Value]) -> Result<Vec<f32>, Mismatch> {
        let mismatch = || Mismatch { widths: vec![] };
        let compute = self
            .constant
            .realisations
            .frame
            .as_ref()
            .ok_or_else(mismatch)?;
        match compute(arguments).map_err(|_| mismatch())? {
            Value::Number(result) => Ok(result),
            Value::Nat(n) => Ok(vec![n as f32]),
            Value::Bool(b) => Ok(vec![if b { 1.0 } else { 0.0 }]),
            _ => Err(mismatch()),
        }
    }

    /// The kernel types of the declared parameters, when each has one.
    fn declared_domains(&self) -> Option<Vec<Term>> {
        let bridge = Bridge::default();
        self.constant
            .parameters
            .iter()
            .map(|p| bridge.to_kernel(&p.ty))
            .collect()
    }

    /// The builtin as a closed term: λs around a `Prim` node, so it applies one argument at a
    /// time like any function, typed by its applications (`Poly`).
    pub fn term(self: &Arc<Self>, hint: Hint) -> Term {
        let arity = self.arity();
        let params = (0..arity)
            .rev()
            .map(|k| Term::new(Param(k as i32), ()))
            .collect();
        let node = Term::new(
            Prim {
                builtin: self.clone(),
                hint: hint.clone(),
            },
            params,
        );
        if self.constant.typing.is_none()
            && let Some(domains) = self.declared_domains()
        {
            // Declared types: a curried function of those types, which applies partly too.
            let names = self.constant.parameters.iter().map(|p| p.name.clone());
            let named: Vec<(Term, String)> = domains.into_iter().zip(names).collect();
            return named.into_iter().rev().fold(node, |body, (domain, name)| {
                let hint = Hint {
                    name: Some(name.as_str().into()),
                    span: hint.span.clone(),
                };
                Term::new(LamOf(hint.clone()), (domain, Term::new(Lam(hint), body)))
            });
        }
        let function = (0..arity).fold(node, |body, _| Term::new(Lam(hint.clone()), body));
        Poly::term(Arc::new(Typing(self.clone())), function, hint)
    }
}

/// A builtin's typing: the argument types through the bridge to the constant's rule, and back.
#[derive(Debug)]
struct Typing(Arc<Builtin>);

impl AppliedTyping for Typing {
    fn name(&self) -> &str {
        &self.0.name
    }

    fn arity(&self) -> usize {
        self.0.arity()
    }

    fn infer(&self, arguments: &[Term], cx: &mut Checker) -> Result<Term, TypeError> {
        let is_hole = |a: &Term| a.get::<crate::hole::Hole>().is_some();
        let mut known = Vec::new();
        for argument in arguments {
            known.push(match is_hole(argument) {
                true => None,
                false => Some(cx.infer(argument)?),
            });
        }
        // A hole takes the type of the first argument that is not one; with holes alone, the
        // narrowest number the constant accepts (`length _` takes a `Num 1`, `cross _ _` `Num 3`s).
        let candidates: Vec<Term> = match known.iter().flatten().next() {
            Some(ty) => vec![ty.clone()],
            None => (1..=HOLE_WIDEST).map(crate::kernel::num_type).collect(),
        };
        let mut failed = None;
        for hole_type in candidates {
            let types: Vec<Term> = known
                .iter()
                .map(|ty| ty.clone().unwrap_or_else(|| hole_type.clone()))
                .collect();
            match self.result_of(&types, cx) {
                Ok(result) => {
                    for argument in arguments.iter().filter(|a| is_hole(a)) {
                        cx.check(argument, &hole_type)?;
                    }
                    return Ok(result);
                }
                Err(error) => failed = Some(error),
            }
        }
        Err(failed.expect("at least one candidate type"))
    }
}

/// The widest number a hole is tried at when nothing beside it says its width.
const HOLE_WIDEST: i64 = 4;

impl Typing {
    /// The constant's result type for arguments of `types`.
    fn result_of(&self, types: &[Term], cx: &mut Checker) -> Result<Term, TypeError> {
        let mut bridge = Bridge::default();
        let mut module_types = Vec::new();
        for ty in types {
            let module_type = bridge.to_module(ty, cx);
            module_types.push(module_type.ok_or_else(|| cx.mismatch(&"a number", &cx.show(ty)))?);
        }
        let result = self
            .0
            .result_type(&module_types)
            .map_err(|message| cx.error(message))?;
        bridge
            .to_kernel(&result)
            .ok_or_else(|| cx.error(format!("{}: result type unknown", self.0.name)))
    }
}

/// A builtin applied to its arguments.
#[derive(Clone, Debug)]
pub struct Prim {
    pub builtin: Arc<Builtin>,
    pub hint: Hint,
}

impl PartialEq for Prim {
    fn eq(&self, other: &Self) -> bool {
        self.builtin.name == other.builtin.name
    }
}

impl Symbol for Prim {
    type Children = Vec<Term>;

    /// Folds when every argument is a number or a tuple of numbers; distributes a component-wise
    /// builtin over tuple arguments. Looks at the elements of a tuple argument as well as at the
    /// argument: each is taken to weak head normal form, so a stuck node stays stuck when its
    /// children are reduced.
    fn rule(&self, children: Vec<Term>) -> Result<Term, Vec<Term>> {
        let children: Vec<Term> = children.into_iter().map(Term::whnf).collect();
        if let Some(values) = children.iter().map(numbers).collect::<Option<Vec<_>>>() {
            let arguments: Vec<&[f32]> = values.iter().map(Vec::as_slice).collect();
            let whole = matches!(
                self.builtin.result_type(&shapes(&children, &values)),
                Ok(Type::Nat)
            );
            return match self.builtin.apply(&arguments) {
                Ok(result) if whole => Ok(Term::new(Int(result[0] as i64), ())),
                Ok(result) => Ok(number_term(&result)),
                Err(_) => Err(children),
            };
        }
        if self.builtin.is_componentwise()
            && let Some(spread) = self.distribute(&children)
        {
            return Ok(spread);
        }
        Err(children)
    }

    fn span(&self) -> Option<Range<usize>> {
        self.hint.span.clone()
    }

    /// The constant's typing on the arguments' types.
    fn infer(&self, children: &Vec<Term>, cx: &mut Checker) -> Result<Term, TypeError> {
        Typing(self.builtin.clone()).infer(children, cx)
    }

    fn display(&self, children: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}(", self.builtin.name)?;
        for (i, c) in children.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{c}")?;
        }
        write!(f, ")")
    }
}

impl Prim {
    /// `add (a, b) (c, d)` to `(add a c, add b d)`; a non-tuple argument goes to every
    /// component. `None` when no argument is a tuple or the tuples differ in size.
    fn distribute(&self, children: &[Term]) -> Option<Term> {
        let tuples: Vec<Option<&Vec<Term>>> = children
            .iter()
            .map(|c| c.get::<Tup>().map(|(_, e)| e))
            .collect();
        let width = tuples.iter().flatten().map(|e| e.len()).next()?;
        if width == 0 || tuples.iter().flatten().any(|e| e.len() != width) {
            return None;
        }
        let component = |i: usize| {
            let arguments = children
                .iter()
                .zip(&tuples)
                .map(|(c, t)| t.map_or_else(|| c.clone(), |e| e[i].clone()))
                .collect();
            Term::new(self.clone(), arguments)
        };
        Some(Term::new(Tup, (0..width).map(component).collect()))
    }
}

/// The numbers a term in weak head normal form stands for: one for a number, one per element
/// for a tuple of numbers.
fn numbers(term: &Term) -> Option<Vec<f32>> {
    if let Some(x) = number(term) {
        return Some(vec![x]);
    }
    let (_, elements) = term.get::<Tup>()?;
    if elements.is_empty() {
        return None;
    }
    elements.iter().map(|e| number(&e.clone().whnf())).collect()
}

/// A `Float`, or an `Int` read as one.
pub fn number(term: &Term) -> Option<f32> {
    if let Some((Float(x), _)) = term.get::<Float>() {
        return Some(*x);
    }
    term.get::<Int>().map(|(Int(i), _)| *i as f32)
}

fn number_term(values: &[f32]) -> Term {
    let float = |x: &f32| Term::new(Float(*x), ());
    match values {
        [x] => float(x),
        _ => Term::new(Tup, values.iter().map(float).collect()),
    }
}

/// The module types of number arguments: `Nat` for an integer literal, `Num n` otherwise.
fn shapes(children: &[Term], values: &[Vec<f32>]) -> Vec<Type> {
    children
        .iter()
        .zip(values)
        .map(|(c, v)| {
            if c.get::<Int>().is_some() {
                Type::Nat
            } else {
                Type::num(v.len() as u32)
            }
        })
        .collect()
}
