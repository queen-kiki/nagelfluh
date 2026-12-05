//! Bridges a `nagelfluh_module::Module`'s numeric constants to pure kernel `Builtin` values.

use std::sync::Arc;

use nagelfluh_module::{Constant, Declaration, Kind, Module, Type, Value};

use crate::{
    kernel::{Builtin, Finding, Primitive, PrimitiveError, Term, builtin},
    parse::SyntaxError,
};

#[derive(Clone)]
pub struct ModuleConstant {
    pub module: String,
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

    fn result_width(&self, widths: &[usize]) -> Option<usize> {
        if let Some(rule) = &self.constant.widths {
            return rule(widths);
        }
        let expected: Vec<usize> = self
            .constant
            .parameters
            .iter()
            .map(|p| match p.ty {
                Type::Num(w) => w,
                _ => 1,
            })
            .collect();
        if widths != expected.as_slice() {
            return None;
        }
        match self.constant.result {
            Type::Num(w) => Some(w),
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
            other => Err(self.error(format!("gave {other:?}, not numbers"))),
        }
    }

    fn preserves_int(&self) -> bool {
        self.constant.realisations.preserves_int
    }

    fn returns_int(&self) -> bool {
        self.constant.realisations.returns_int
    }
}

/// Why a declaration of a native module was not bridged to a kernel value.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum Unmapped {
    #[error("not a numeric constant")]
    Unsupported,
    #[error("parameter `{parameter}` is a function")]
    Function { parameter: String },
    #[error("definition syntax error")]
    DefinitionSyntax { errors: Vec<SyntaxError> },
    #[error("definition findings")]
    DefinitionRuns { findings: Vec<Finding> },
}

/// Bridges a single declaration of `module_name`.
pub fn member(
    module_name: &str,
    declaration: &Declaration,
    _types: &dyn Fn(&str) -> Option<Term>,
) -> Result<Term, Unmapped> {
    bridge_declaration(module_name, declaration).ok_or(Unmapped::Unsupported)
}

/// The result of bridging a native module's declarations.
pub struct Bridged {
    pub members: Vec<(String, Term)>,
    pub unmapped: Vec<String>,
}

/// Bridges the numeric constants of `module` into kernel `Builtin`s.
pub fn bridge(module: &Module) -> Bridged {
    bridge_with(module, &[])
}

/// Bridges `module` (ignoring external base types since the reduced core has no opaque types).
pub fn bridge_with(module: &Module, _extra_types: &[(String, Term)]) -> Bridged {
    let mut members = Vec::new();
    let mut unmapped = Vec::new();
    for declaration in &module.declarations {
        match bridge_declaration(&module.name, declaration) {
            Some(term) => members.push((declaration.name.clone(), term)),
            None => unmapped.push(declaration.name.clone()),
        }
    }
    Bridged { members, unmapped }
}

fn bridge_declaration(module_name: &str, declaration: &Declaration) -> Option<Term> {
    let Kind::Constant(constant) = &declaration.kind else {
        return None;
    };
    let all_nums = constant
        .parameters
        .iter()
        .all(|p| matches!(p.ty, Type::Num(_)))
        && matches!(constant.result, Type::Num(_));
    let has_cpu =
        constant.realisations.frame.is_some() || constant.realisations.fold.is_some();
    if !all_nums || !has_cpu {
        return None;
    }
    let prim = Arc::new(ModuleConstant {
        module: module_name.to_owned(),
        name: declaration.name.clone(),
        constant: constant.clone(),
    });
    Some(builtin(prim))
}

/// The `ModuleConstant` behind a builtin term, if any.
pub fn module_constant(term: &Term) -> Option<&ModuleConstant> {
    let (Builtin { primitive }, _) = term.get::<Builtin>()?;
    (primitive.as_ref() as &dyn std::any::Any).downcast_ref::<ModuleConstant>()
}
