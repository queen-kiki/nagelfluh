//! A module's declarations as values of the kernel, by their shape, never by their name:
//!
//! - a base type is an `OpaqueType` atom on level 1;
//! - a constant over numbers and values of base types (a `Type::Named` is the base type of that
//!   name among the module's members and those of the modules it requires) is a builtin
//!   (`Primitive`): with a number result, when it has a CPU realisation (which reads the values
//!   of base types it is given) or the host supplies it; with a result of a base type, when it
//!   has a `track` realisation, which the kernel never runs. Its `widths` (or its declared types)
//!   give the result width, a value of a base type one atom;
//! - a parameter that is a function from numbers to numbers takes a function, which the kernel
//!   opens on fresh numbers (`kernel/opened.rs`); its width is one atom;
//! - a constant with a `filter` realisation is a filter function over a host's `Filter`: the
//!   numbers before its function parameter are the filter's, the signal is the function, the
//!   time the last.
//!
//! Givens and definitions are not values of the bridge: givens are written `given T` in a
//! program, definitions are loaded by the host as source text. What the kernel cannot take is
//! listed as `Unmapped`. Knows the kernel and the glue crate, no particular module. Over 300
//! lines: one bridge, a case per shape of declaration.

use std::sync::Arc;

use nagelfluh_module::{
    Constant, Declaration, FilterRun, Kind, Module, RealisationError, Type, Value,
};

use crate::{
    kernel::{
        Builtin, Filter, FilterFunction, Finding, OpaqueType, Primitive, PrimitiveError, Term,
        builtin, filter_function, opaque_type,
    },
    parse::SyntaxError,
};

/// A constant of a module, computing as a builtin: its module, its name, the constant, and the
/// type atom of each parameter and of the result that is a base type other than numbers.
#[derive(Clone)]
pub struct ModuleConstant {
    pub module: String,
    pub name: String,
    pub constant: Constant,
    pub parameter_types: Vec<Option<Term>>,
    /// For each parameter that is a function of numbers, how many it takes.
    pub parameter_functions: Vec<Option<usize>>,
    pub result_type: Option<Term>,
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

    /// Its CPU realisation on values, numbers or handles: numbers.
    pub fn compute_values(&self, values: &[Value]) -> Result<Vec<f64>, PrimitiveError> {
        let realisations = &self.constant.realisations;
        let compute = realisations
            .frame
            .as_ref()
            .or(realisations.fold.as_ref())
            .ok_or_else(|| self.error("no CPU realisation".into()))?;
        match compute(values).map_err(|e| self.error(e.to_string()))? {
            Value::Number(result) => Ok(result),
            Value::Handle(handle) => Err(self.error(format!("gave {handle:?}, not numbers"))),
        }
    }

    /// Its `track` realisation on values: a whole-track value.
    pub fn compute_track(&self, values: &[Value]) -> Result<Value, RealisationError> {
        let track = self.constant.realisations.track.as_ref();
        let track = track.ok_or_else(|| RealisationError::Failed {
            declaration: self.name.clone(),
            message: "no track realisation".into(),
        })?;
        (track.compute)(values)
    }
}

/// The module constant a primitive is, when it is one.
pub fn module_constant(primitive: &dyn Primitive) -> Option<&ModuleConstant> {
    let any: &dyn std::any::Any = primitive;
    any.downcast_ref::<ModuleConstant>()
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

    /// Through `widths`, else the declared widths exactly; a value of a base type is one atom.
    fn result_width(&self, widths: &[usize]) -> Option<usize> {
        if widths.len() != self.arity() {
            return None;
        }
        if let Some(rule) = &self.constant.widths {
            return rule(widths);
        }
        let declared = self.constant.parameters.iter().map(|p| width_of(&p.ty));
        let fits = declared.zip(widths).all(|(d, &w)| d == Some(w));
        fits.then(|| width_of(&self.constant.result)).flatten()
    }

    fn compute(&self, arguments: &[Vec<f64>]) -> Result<Vec<f64>, PrimitiveError> {
        let values: Vec<Value> = arguments.iter().cloned().map(Value::Number).collect();
        self.compute_values(&values)
    }

    fn supplied(&self) -> bool {
        self.constant.realisations.supplied
    }

    fn parameter_type(&self, index: usize) -> Option<Term> {
        self.parameter_types.get(index).cloned().flatten()
    }

    fn parameter_function(&self, index: usize) -> Option<usize> {
        self.parameter_functions.get(index).copied().flatten()
    }

    fn result_type(&self) -> Option<Term> {
        self.result_type.clone()
    }
}

/// The atoms of a value of a declared type: its numbers, or one for a base type or a function.
fn width_of(ty: &Type) -> Option<usize> {
    match ty {
        Type::Num(width) => Some(*width),
        Type::Named(_) | Type::Function { .. } => Some(1),
    }
}

/// How many numbers a function of numbers to numbers takes; `None` for any other type.
fn function_of_numbers(ty: &Type) -> Option<usize> {
    match ty {
        Type::Function { parameter, result } => match (&**parameter, &**result) {
            (Type::Num(takes), Type::Num(_)) => Some(*takes),
            _ => None,
        },
        _ => None,
    }
}

/// The WGSL expression of a primitive that is a module's constant, when it has one.
pub fn wgsl_of(primitive: &dyn Primitive) -> Option<&str> {
    module_constant(primitive)?.wgsl()
}

/// A constant with a filter realisation, as a kernel `Filter`, and its declaration.
pub struct ModuleFilter {
    pub name: String,
    pub numbers: usize,
    pub run: FilterRun,
    pub constant: Constant,
}

/// The module filter a filter is, when it is one.
pub fn module_filter(filter: &dyn Filter) -> Option<&ModuleFilter> {
    let any: &dyn std::any::Any = filter;
    any.downcast_ref::<ModuleFilter>()
}

/// The declared parameters of a builtin or filter that holds no argument yet and is a module's
/// constant: what an editor shows as its rows.
pub fn declared_parameters(value: &Term) -> Option<&[nagelfluh_module::Parameter]> {
    if let Some((builtin, held)) = value.get::<Builtin>() {
        let constant = module_constant(builtin.primitive.as_ref()).filter(|_| held.is_empty())?;
        return Some(&constant.constant.parameters);
    }
    let (function, held) = value.get::<FilterFunction>()?;
    let filter = module_filter(function.filter.as_ref()).filter(|_| held.is_empty())?;
    Some(&filter.constant.parameters)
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
    /// A result that is a function, or a parameter that is one not from numbers to numbers.
    Function { parameter: String },
    /// A `Type::Named` that is no base type of the module or of those it requires.
    UnknownType { name: String },
    /// A filter whose parameters are not numbers, one function of numbers, and a time.
    FilterShape,
    /// With a number result, neither a CPU realisation nor supplied by the host; with a result
    /// of a base type, no `track` realisation.
    NoRealisation,
}

/// The members of a module the bridge maps, by name, and the declarations it does not, with
/// why.
pub struct Bridged {
    pub members: Vec<(String, Term)>,
    pub unmapped: Vec<(String, Unmapped)>,
}

/// A module without required modules: its base types are its own.
pub fn bridge(module: &Module) -> Bridged {
    let mut bridged = Bridged {
        members: Vec::new(),
        unmapped: Vec::new(),
    };
    for declaration in &module.declarations {
        let types = |name: &str| base_type(&bridged.members, name);
        match member(&module.name, declaration, &types) {
            Ok(term) => bridged.members.push((declaration.name.clone(), term)),
            Err(why) => bridged.unmapped.push((declaration.name.clone(), why)),
        }
    }
    bridged
}

/// The base type `name` among `members`.
fn base_type(members: &[(String, Term)], name: &str) -> Option<Term> {
    members
        .iter()
        .find(|(member, term)| member == name && term.get::<OpaqueType>().is_some())
        .map(|(_, term)| term.clone())
}

/// The base type of a name, as the module declaring a constant sees it.
pub type BaseTypes<'a> = &'a dyn Fn(&str) -> Option<Term>;

/// One declaration of the module `module` as a value of the kernel; `types` gives the base type
/// a `Type::Named` names.
pub fn member(module: &str, declaration: &Declaration, types: BaseTypes) -> Result<Term, Unmapped> {
    match &declaration.kind {
        Kind::Type => Ok(opaque_type(module, &declaration.name, 1)),
        Kind::Constant(constant) if constant.realisations.filter.is_some() => {
            as_filter(&declaration.name, constant)
        }
        Kind::Constant(constant) => as_builtin(module, &declaration.name, constant, types),
        Kind::Given(_) => Err(Unmapped::Given),
        Kind::Definition { .. } => Err(Unmapped::Definition),
    }
}

fn as_builtin(
    module: &str,
    name: &str,
    constant: &Constant,
    types: BaseTypes,
) -> Result<Term, Unmapped> {
    let parameter_functions: Vec<Option<usize>> = constant
        .parameters
        .iter()
        .map(|p| function_of_numbers(&p.ty))
        .collect();
    let parameter_types = constant
        .parameters
        .iter()
        .zip(&parameter_functions)
        .map(|(p, function)| match function {
            Some(_) => Ok(None),
            None => type_atom(&p.ty, &p.name, types),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let result_type = type_atom(&constant.result, "result", types)?;
    let realisations = &constant.realisations;
    let realised = match result_type {
        Some(_) => realisations.track.is_some(),
        None => {
            realisations.frame.is_some() || realisations.fold.is_some() || realisations.supplied
        }
    };
    if !realised {
        return Err(Unmapped::NoRealisation);
    }
    Ok(builtin(Arc::new(ModuleConstant {
        module: module.to_owned(),
        name: name.to_owned(),
        constant: constant.clone(),
        parameter_types,
        parameter_functions,
        result_type,
    })))
}

/// The type atom of a declared type that is a base type, `None` for numbers.
fn type_atom(ty: &Type, parameter: &str, types: BaseTypes) -> Result<Option<Term>, Unmapped> {
    match ty {
        Type::Num(_) => Ok(None),
        Type::Named(name) => types(name)
            .map(Some)
            .ok_or_else(|| Unmapped::UnknownType { name: name.clone() }),
        Type::Function { .. } => Err(Unmapped::Function {
            parameter: parameter.to_owned(),
        }),
    }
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
            constant: constant.clone(),
        }))),
        _ => Err(Unmapped::FilterShape),
    }
}
