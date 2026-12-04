//! A module's declarations as values of the kernel, by their shape, never by their name:
//!
//! - a base type is an `OpaqueType` atom on level 1;
//! - a constant over numbers with a CPU realisation, or one the host supplies, is a builtin
//!   (`Primitive`); its `widths` (or its declared types) give the result width;
//! - a constant with a `filter` realisation is a filter function over a host's `Filter`: the
//!   numbers before its function parameter are the filter's, the signal is the function, the
//!   time the last.
//!
//! Givens and definitions are not values of the bridge: givens are written `given T` in a
//! program, definitions are loaded by the host as source text. What the kernel cannot take is
//! listed as `Unmapped`. Knows the kernel and the glue crate, no particular module.

use std::sync::Arc;

use nagelfluh_module::{Constant, Declaration, FilterRun, Kind, Module, Type, Value};

use crate::{
    kernel::{
        Filter, Finding, Primitive, PrimitiveError, Term, builtin, filter_function, opaque_type,
    },
    parse::SyntaxError,
};

/// A constant of a module, computing as a builtin.
#[derive(Clone)]
pub struct ModuleConstant {
    pub name: String,
    pub constant: Constant,
}

impl std::fmt::Debug for ModuleConstant {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.name)
    }
}

impl ModuleConstant {
    fn error(&self, message: String) -> PrimitiveError {
        PrimitiveError {
            name: self.name.clone(),
            message,
        }
    }

    /// The WGSL expression with `{0}`, `{1}`, .. for the arguments, when it has one.
    pub fn wgsl(&self) -> Option<&str> {
        let pixel = self.constant.realisations.pixel.as_ref();
        pixel.map(|w| w.expression.as_str())
    }
}

impl Primitive for ModuleConstant {
    fn name(&self) -> &str {
        &self.name
    }

    fn arity(&self) -> usize {
        self.constant.parameters.len()
    }

    fn componentwise(&self) -> bool {
        self.constant.componentwise
    }

    /// Through `widths`, else the declared widths exactly.
    fn result_width(&self, widths: &[usize]) -> Option<usize> {
        if widths.len() != self.arity() {
            return None;
        }
        if let Some(rule) = &self.constant.widths {
            return rule(widths);
        }
        let declared = self.constant.parameters.iter().map(|p| &p.ty);
        let types: Vec<Type> = widths.iter().map(|&w| Type::num(w)).collect();
        match &self.constant.result {
            Type::Num(width) if declared.eq(types.iter()) => Some(*width),
            _ => None,
        }
    }

    fn compute(&self, arguments: &[Vec<f64>]) -> Result<Vec<f64>, PrimitiveError> {
        let realisations = &self.constant.realisations;
        let compute = realisations
            .frame
            .as_ref()
            .or(realisations.fold.as_ref())
            .ok_or_else(|| self.error("no CPU realisation".into()))?;
        let values: Vec<Value> = arguments.iter().cloned().map(Value::Number).collect();
        match compute(&values).map_err(|e| self.error(e.to_string()))? {
            Value::Number(result) => Ok(result),
            Value::Handle(handle) => Err(self.error(format!("gave {handle:?}, not numbers"))),
        }
    }

    fn supplied(&self) -> bool {
        self.constant.realisations.supplied
    }
}

/// The WGSL expression of a primitive that is a module's constant, when it has one.
pub fn wgsl_of(primitive: &dyn Primitive) -> Option<&str> {
    let any: &dyn std::any::Any = primitive;
    any.downcast_ref::<ModuleConstant>()?.wgsl()
}

/// A constant with a filter realisation, as a kernel `Filter`.
pub struct ModuleFilter {
    pub name: String,
    pub numbers: usize,
    pub run: FilterRun,
}

impl std::fmt::Debug for ModuleFilter {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.name)
    }
}

impl Filter for ModuleFilter {
    fn name(&self) -> &str {
        &self.name
    }

    fn parameters(&self) -> usize {
        self.numbers
    }

    fn run(&self, parameters: &[f32], step_seconds: f32, input: &[f32]) -> Vec<f32> {
        (self.run)(parameters, step_seconds, input)
    }
}

/// Why a declaration of a module is not a value of the kernel.
#[derive(Debug, Clone, PartialEq)]
pub enum Unmapped {
    /// Givens are written `given T` in a program.
    Given,
    /// Source text, loaded by the host.
    Definition,
    /// A definition whose source does not parse.
    DefinitionSyntax { errors: Vec<SyntaxError> },
    /// A definition that does not run to a value without errors.
    DefinitionRuns { findings: Vec<Finding> },
    /// A parameter that is not numbers (a module's base type), outside a filter's signal.
    ParameterNotNumbers { parameter: String },
    /// A filter whose parameters are not numbers, one function of numbers, and a time.
    FilterShape,
    /// Neither a CPU realisation, nor a filter, nor supplied by the host.
    NoRealisation,
}

/// The members of a module the bridge maps, by name, and the declarations it does not, with
/// why.
pub struct Bridged {
    pub members: Vec<(String, Term)>,
    pub unmapped: Vec<(String, Unmapped)>,
}

pub fn bridge(module: &Module) -> Bridged {
    let mut bridged = Bridged {
        members: Vec::new(),
        unmapped: Vec::new(),
    };
    for declaration in &module.declarations {
        match member(&module.name, declaration) {
            Ok(term) => bridged.members.push((declaration.name.clone(), term)),
            Err(why) => bridged.unmapped.push((declaration.name.clone(), why)),
        }
    }
    bridged
}

/// One declaration of the module `module` as a value of the kernel.
pub fn member(module: &str, declaration: &Declaration) -> Result<Term, Unmapped> {
    match &declaration.kind {
        Kind::Type => Ok(opaque_type(module, &declaration.name, 1)),
        Kind::Constant(constant) if constant.realisations.filter.is_some() => {
            as_filter(&declaration.name, constant)
        }
        Kind::Constant(constant) => as_builtin(&declaration.name, constant),
        Kind::Given(_) => Err(Unmapped::Given),
        Kind::Definition { .. } => Err(Unmapped::Definition),
    }
}

fn as_builtin(name: &str, constant: &Constant) -> Result<Term, Unmapped> {
    if let Some(p) = constant
        .parameters
        .iter()
        .find(|p| !matches!(p.ty, Type::Num(_)))
    {
        return Err(Unmapped::ParameterNotNumbers {
            parameter: p.name.clone(),
        });
    }
    let realisations = &constant.realisations;
    if realisations.frame.is_none() && realisations.fold.is_none() && !realisations.supplied {
        return Err(Unmapped::NoRealisation);
    }
    Ok(builtin(Arc::new(ModuleConstant {
        name: name.to_owned(),
        constant: constant.clone(),
    })))
}

/// Numbers, then one function from a number to a number, then the time.
fn as_filter(name: &str, constant: &Constant) -> Result<Term, Unmapped> {
    let types: Vec<&Type> = constant.parameters.iter().map(|p| &p.ty).collect();
    let Some((time, before)) = types.split_last() else {
        return Err(Unmapped::FilterShape);
    };
    let Some((signal, numbers)) = before.split_last() else {
        return Err(Unmapped::FilterShape);
    };
    let one = Type::num(1);
    let shaped = **time == one
        && **signal == Type::function(one.clone(), one.clone())
        && numbers.iter().all(|t| **t == one);
    let run = constant.realisations.filter.clone();
    match run {
        Some(run) if shaped => Ok(filter_function(Arc::new(ModuleFilter {
            name: name.to_owned(),
            numbers: numbers.len(),
            run,
        }))),
        _ => Err(Unmapped::FilterShape),
    }
}
