//! The names a source can use without binding them: the types, the givens `p` and `t`, the
//! features of the track, `iterate`, the filters and the builtins. Each name stands for a closed
//! term.
//! Knows the symbols, not the syntax.

use std::{collections::HashMap, ops::Range, sync::Arc};

use nagelfluh_module::{Kind, LoadError, Module, load};

use crate::{
    builtin::Builtin,
    given::{Given, Role},
    iterate::Iterate,
    kernel::{
        BoolType, Hint, Lam, LamOf, NatType, NumType, Param, Term, TextType, Truth, TypeSort,
        if_term, nat_type, unbox_term,
    },
    module_types::NamedType,
    modules,
    signal::{Filtered, Filters, Sample},
};

/// The position, a tuple of three floats.
pub const POSITION: &str = "p";
/// The time of the frame in seconds.
pub const TIME: &str = "t";
pub const ITERATE: &str = "iterate";

/// What the free names of a source resolve to: the core of the calculus, then the declarations
/// of the loaded modules.
#[derive(Clone, Debug)]
pub struct Environment {
    /// The constants of the loaded modules by name.
    constants: HashMap<String, Arc<Builtin>>,
    /// The base types of the loaded modules by name, with how many widths each takes.
    types: HashMap<String, usize>,
    pub filters: Filters,
    /// Names of the features of the track, each a function of time in seconds.
    pub features: Vec<String>,
}

impl Environment {
    /// The standard modules, the standard filters and the given features.
    pub fn new(features: &[String]) -> Self {
        Environment::with_modules(Vec::new(), features).expect("the standard modules load together")
    }

    /// The standard modules and `modules` loaded together; their names are all in scope.
    pub fn with_modules(modules: Vec<Module>, features: &[String]) -> Result<Self, LoadError> {
        let loaded = load(modules::standard().into_iter().chain(modules).collect())?;
        let mut constants = HashMap::new();
        let mut types = HashMap::new();
        for declaration in loaded.modules.iter().flat_map(|m| &m.declarations) {
            match &declaration.kind {
                Kind::Constant(constant) => {
                    let builtin = Builtin::new(&declaration.name, constant.clone());
                    constants.insert(declaration.name.clone(), builtin);
                }
                Kind::TypeFormer(former) => {
                    types.insert(declaration.name.clone(), former.widths);
                }
                Kind::Given(_) | Kind::Definition { .. } => {}
            }
        }
        Ok(Environment {
            constants,
            types,
            filters: Filters::standard(),
            features: features.to_vec(),
        })
    }

    /// The term a free name stands for, written at `span`.
    pub fn lookup(&self, name: &str, span: Range<usize>) -> Option<Term> {
        let hint = Hint::new(name, span);
        match name {
            POSITION => return Some(Given::position(hint)),
            TIME => return Some(Given::term(Role::Time, hint)),
            ITERATE => return Some(Iterate::term(hint)),
            _ => {}
        }
        if let Some(term) = type_name(name, hint.clone()) {
            return Some(term);
        }
        if self.features.iter().any(|f| f == name) {
            return Some(Sample::term(name, hint));
        }
        if let Some(filter) = self.filters.get(name) {
            return Some(Filtered::term(filter, hint));
        }
        if let Some(builtin) = self.constants.get(name) {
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
