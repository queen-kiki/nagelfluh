//! A module's constants as builtins of the kernel: each `Constant` whose parameters are numbers
//! and that computes on the CPU becomes a `Primitive`. Its typing rule (or its declared types)
//! gives the result width, its `componentwise` flag how it takes its arguments, its frame
//! realisation (else its fold) what it computes. What the kernel cannot take yet is listed as
//! `Unmapped`. Knows the kernel and the glue crate, no particular module.
//!
//! The glue crate's numbers are `f32`, the kernel's `f64`: a result comes back as the `f64` of
//! the `f32`'s shortest decimal, so `0.1 + 0.2` is `0.3` and a printed result reads back.

use std::sync::Arc;

use nagelfluh_module::{Constant, Declaration, Kind, Module, Type, Value, Width};

use crate::kernel::{Primitive, PrimitiveError, Term, builtin};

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

    /// Through the typing rule with `Num w` per argument, else the declared types exactly. A
    /// `Nat` or `Bool` result is one number.
    fn result_width(&self, widths: &[usize]) -> Option<usize> {
        if widths.len() != self.arity() {
            return None;
        }
        let types: Vec<Type> = widths
            .iter()
            .map(|&w| u32::try_from(w).ok().map(Type::num))
            .collect::<Option<_>>()?;
        let result = match &self.constant.typing {
            Some(typing) => typing(&types).ok()?,
            None => {
                let declared = self.constant.parameters.iter().map(|p| &p.ty);
                declared
                    .eq(types.iter())
                    .then(|| self.constant.result.clone())?
            }
        };
        match result {
            Type::Num(Width::Literal(width)) => usize::try_from(width).ok(),
            Type::Nat | Type::Bool => Some(1),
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
        let values: Vec<Value> = arguments
            .iter()
            .map(|a| Value::Number(a.iter().map(|&x| x as f32).collect()))
            .collect();
        match compute(&values).map_err(|e| self.error(e.to_string()))? {
            Value::Number(result) => Ok(result.into_iter().map(widen).collect()),
            Value::Nat(n) => Ok(vec![n as f64]),
            Value::Bool(b) => Ok(vec![if b { 1.0 } else { 0.0 }]),
            other => Err(self.error(format!("gave {other:?}, not numbers"))),
        }
    }
}

/// The WGSL expression of a primitive that is a module's constant, when it has one.
pub fn wgsl_of(primitive: &dyn Primitive) -> Option<&str> {
    let any: &dyn std::any::Any = primitive;
    any.downcast_ref::<ModuleConstant>()?.wgsl()
}

/// The `f64` of an `f32`'s shortest decimal.
pub fn widen(x: f32) -> f64 {
    x.to_string().parse().unwrap_or(f64::from(x))
}

/// Why a declaration of a module is not a builtin.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Unmapped {
    /// Base types of modules are not atoms of the kernel yet.
    TypeFormer,
    /// Givens are written `given T` in a program.
    Given,
    /// Source text is not loaded from modules yet.
    Definition,
    /// A parameter that is not numbers (a function, a record, a module's base type).
    ParameterNotNumbers { parameter: String },
    /// Neither a frame nor a fold realisation.
    NoCpuRealisation,
}

/// The builtins of a module, by name, and the declarations that are not, with why.
pub struct Bridged {
    pub builtins: Vec<(String, Term)>,
    pub unmapped: Vec<(String, Unmapped)>,
}

pub fn bridge(module: &Module) -> Bridged {
    let mut bridged = Bridged {
        builtins: Vec::new(),
        unmapped: Vec::new(),
    };
    for declaration in &module.declarations {
        match as_builtin(declaration) {
            Ok(term) => bridged.builtins.push((declaration.name.clone(), term)),
            Err(why) => bridged.unmapped.push((declaration.name.clone(), why)),
        }
    }
    bridged
}

fn as_builtin(declaration: &Declaration) -> Result<Term, Unmapped> {
    let constant = match &declaration.kind {
        Kind::Constant(constant) => constant,
        Kind::TypeFormer(_) => return Err(Unmapped::TypeFormer),
        Kind::Given(_) => return Err(Unmapped::Given),
        Kind::Definition { .. } => return Err(Unmapped::Definition),
    };
    if let Some(p) = constant.parameters.iter().find(|p| !numbers(&p.ty)) {
        return Err(Unmapped::ParameterNotNumbers {
            parameter: p.name.clone(),
        });
    }
    let realisations = &constant.realisations;
    if realisations.frame.is_none() && realisations.fold.is_none() {
        return Err(Unmapped::NoCpuRealisation);
    }
    Ok(builtin(Arc::new(ModuleConstant {
        name: declaration.name.clone(),
        constant: constant.clone(),
    })))
}

fn numbers(ty: &Type) -> bool {
    matches!(ty, Type::Num(_) | Type::Nat)
}
