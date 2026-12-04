//! The names a source can use without binding them: the core of the calculus (its types,
//! `iterate`, `if`, `unbox`), the features of the track, and every declaration of the loaded
//! modules: givens, constants (filters among them), base types. Each name stands for a closed
//! term.
//! Knows the symbols, not the syntax.

use std::{collections::HashMap, ops::Range, sync::Arc};

use nagelfluh_module::{
    ColourRole, Declaration, GivenStage, Kind, LoadError, Module, Type, Width, load,
};

use crate::{
    builtin::Builtin,
    given::{Given, Role},
    iterate::Iterate,
    kernel::{
        BoolType, Checker, Hint, Lam, LamOf, NatType, NumType, Param, Term, TextType, Truth,
        TypeSort, if_term, nat_type, unbox_term,
    },
    module_types::NamedType,
    modules,
    parse::parse_in,
    signal::{Filtered, Sample},
};

pub const ITERATE: &str = "iterate";

/// Modules that do not load together, or a definition of one that does not check.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum ModuleError {
    #[error(transparent)]
    Load(#[from] LoadError),
    #[error("{module}: definition {name}: {message}")]
    Definition {
        module: String,
        name: String,
        message: String,
    },
}

/// A constant of a loaded module, with the module's name.
#[derive(Clone, Debug)]
pub struct ModuleConstant {
    pub module: String,
    pub name: String,
    pub builtin: Arc<Builtin>,
}

/// What the free names of a source resolve to: the core of the calculus, then the declarations
/// of the loaded modules.
#[derive(Clone)]
pub struct Environment {
    /// The constants of the loaded modules by name.
    constants: HashMap<String, Arc<Builtin>>,
    /// The base types of the loaded modules by name, with how many widths each takes.
    types: HashMap<String, usize>,
    /// The givens of the loaded modules by name: how they are read, as a term.
    givens: HashMap<String, Arc<dyn Fn(Hint) -> Term + Send + Sync>>,
    /// The definitions of the loaded modules by name, checked.
    definitions: HashMap<String, Term>,
    /// The givens of the loaded modules, by name, with their types, in load order.
    given_types: Vec<(String, Type)>,
    /// The colour role each base type's declaration states, by the type's name.
    type_roles: HashMap<String, ColourRole>,
    /// The module that declared each constant, by the constant's name.
    constant_modules: HashMap<String, String>,
    /// Names of the features of the track, each a function of time in seconds.
    pub features: Vec<String>,
}

impl std::fmt::Debug for Environment {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut names: Vec<&String> = self.constants.keys().chain(self.givens.keys()).collect();
        names.sort();
        write!(f, "Environment {names:?}")
    }
}

impl Environment {
    /// The standard modules and the given features.
    pub fn new(features: &[String]) -> Self {
        Environment::with_modules(Vec::new(), features).expect("the standard modules load together")
    }

    /// The standard modules and `modules` loaded together; their names are all in scope.
    /// A definition is read and checked against the declarations before it, in load order.
    pub fn with_modules(modules: Vec<Module>, features: &[String]) -> Result<Self, ModuleError> {
        let loaded = load(modules::standard().into_iter().chain(modules).collect())?;
        let mut environment = Environment {
            constants: HashMap::new(),
            types: HashMap::new(),
            givens: HashMap::new(),
            definitions: HashMap::new(),
            given_types: Vec::new(),
            constant_modules: HashMap::new(),
            type_roles: HashMap::new(),
            features: features.to_vec(),
        };
        for module in &loaded.modules {
            for declaration in &module.declarations {
                environment.declare(&module.name, declaration)?;
            }
        }
        Ok(environment)
    }

    fn declare(&mut self, module: &str, declaration: &Declaration) -> Result<(), ModuleError> {
        let name = declaration.name.clone();
        match &declaration.kind {
            Kind::Constant(constant) => {
                self.constants
                    .insert(name.clone(), Builtin::new(&name, constant.clone()));
                self.constant_modules.insert(name.clone(), module.into());
            }
            Kind::TypeFormer(former) => {
                self.type_roles.insert(name.clone(), declaration.colour);
                self.types.insert(name, former.widths);
            }
            Kind::Given(given) => {
                self.given_types.push((name.clone(), given.ty.clone()));
                let term = given_term(name.as_str().into(), &given.ty, &given.stage);
                self.givens.insert(name, term);
            }
            Kind::Definition { source } => {
                let term = self
                    .definition(source)
                    .map_err(|message| ModuleError::Definition {
                        module: module.into(),
                        name: name.clone(),
                        message,
                    })?;
                self.definitions.insert(name, term);
            }
        }
        Ok(())
    }

    /// A definition's term, parsed and checked in this environment.
    fn definition(&self, source: &str) -> Result<Term, String> {
        let term = parse_in(source, self)
            .map_err(|errors| {
                errors
                    .first()
                    .map_or("syntax error".into(), |e| e.message.clone())
            })?
            .ok_or("empty definition")?;
        let mut checker = match self.lookup("add", 0..0) {
            Some(add) => Checker::with_nat_add(add),
            None => Checker::new(),
        };
        checker.infer(&term).map_err(|e| e.message)?;
        Ok(term)
    }

    /// The colour role a base type's declaration states; a number's for a name it does not know.
    pub fn type_role(&self, name: &str) -> ColourRole {
        self.type_roles.get(name).copied().unwrap_or_default()
    }

    /// A loaded module's constant by name.
    pub fn constant(&self, name: &str) -> Option<Arc<Builtin>> {
        self.constants.get(name).cloned()
    }

    /// The givens whose type is the base type `ty` (`audio` for `Sound`).
    pub fn givens_of_type(&self, ty: &str) -> Vec<String> {
        let matches = |t: &Type| matches!(t, Type::Named { name, .. } if name == ty);
        self.given_types
            .iter()
            .filter(|(_, t)| matches(t))
            .map(|(n, _)| n.clone())
            .collect()
    }

    /// The declared constants by module, for a list of what can be added.
    pub fn constants(&self) -> Vec<ModuleConstant> {
        let mut all: Vec<ModuleConstant> = self
            .constants
            .iter()
            .map(|(name, builtin)| ModuleConstant {
                module: self.constant_modules.get(name).cloned().unwrap_or_default(),
                name: name.clone(),
                builtin: builtin.clone(),
            })
            .collect();
        all.sort_by(|a, b| (&a.module, &a.name).cmp(&(&b.module, &b.name)));
        all
    }

    /// The term a free name stands for, written at `span`.
    pub fn lookup(&self, name: &str, span: Range<usize>) -> Option<Term> {
        let hint = Hint::new(name, span);
        if name == ITERATE {
            return Some(Iterate::term(hint));
        }
        if let Some(term) = type_name(name, hint.clone()) {
            return Some(term);
        }
        if self.features.iter().any(|f| f == name) {
            return Some(Sample::term(name, hint));
        }
        if let Some(term) = self.definitions.get(name) {
            return Some(term.clone());
        }
        if let Some(given) = self.givens.get(name) {
            return Some(given(hint));
        }
        if let Some(builtin) = self.constants.get(name) {
            if Filtered::signal_at(builtin).is_some() {
                return Some(Filtered::term(builtin.clone(), hint));
            }
            return Some(builtin.term(hint));
        }
        self.types
            .get(name)
            .map(|&widths| base_type(name, widths, hint))
    }
}

/// The types and the booleans by their names.
fn type_name(name: &str, hint: Hint) -> Option<Term> {
    let atom = |term: Term| Some(term);
    match name {
        "Type" => atom(Term::new(TypeSort, ())),
        "Nat" => atom(Term::new(NatType, ())),
        "Bool" => atom(Term::new(BoolType, ())),
        "Text" => atom(Term::new(TextType, ())),
        "true" => atom(Term::new(Truth(true), ())),
        "false" => atom(Term::new(Truth(false), ())),
        "if" => atom(if_term(hint)),
        "unbox" => atom(unbox_term(hint)),
        "Num" => atom(family(Term::new(NumType, [Term::new(Param(0), ())]), hint)),
        _ => None,
    }
}

/// `(n : Nat) => body`: a type family over a width.
fn family(body: Term, hint: Hint) -> Term {
    Term::new(
        LamOf(hint.clone()),
        (nat_type(), Term::new(Lam(hint), body)),
    )
}

/// A module's base type: itself, or a family over its widths.
fn base_type(name: &str, widths: usize, hint: Hint) -> Term {
    let parameters = (0..widths)
        .rev()
        .map(|k| Term::new(Param(k as i32), ()))
        .collect();
    let body = Term::new(NamedType { name: name.into() }, parameters);
    (0..widths).fold(body, |body, _| family(body, hint.clone()))
}

/// How a declared given of type `Num n` is read: one given per component, in the stage its
/// declaration states.
fn given_term(
    name: Arc<str>,
    ty: &Type,
    stage: &GivenStage,
) -> Arc<dyn Fn(Hint) -> Term + Send + Sync> {
    if let Type::Named { name: ty, .. } = ty {
        let (name, ty): (Arc<str>, Arc<str>) = (name, ty.as_str().into());
        return Arc::new(move |hint| {
            Given::term(
                Role::Track {
                    name: name.clone(),
                    ty: ty.clone(),
                },
                hint,
            )
        });
    }
    let width = match ty {
        Type::Num(Width::Literal(n)) => *n as usize,
        _ => 1,
    };
    let stage = stage.clone();
    Arc::new(move |hint| {
        let role = |component| match &stage {
            GivenStage::Pixel { wgsl } => Role::Pixel {
                name: name.clone(),
                component,
                width,
                wgsl: wgsl.as_str().into(),
            },
            GivenStage::Frame | GivenStage::Track => Role::Frame {
                name: name.clone(),
                component,
                width,
            },
        };
        Given::declared(width, role, hint)
    })
}
