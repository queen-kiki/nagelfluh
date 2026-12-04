//! Modules and loading them together: requirements met, every base type declared once, every
//! name declared once, every base type a declaration mentions declared by a module it requires
//! or by itself.

use crate::declaration::{Declaration, Kind};

/// A named bundle of declarations, and the modules whose types it uses.
#[derive(Clone)]
pub struct Module {
    pub name: String,
    pub requires: Vec<String>,
    pub declarations: Vec<Declaration>,
}

/// Modules in an order where every module comes after those it requires.
#[derive(Clone)]
pub struct Loaded {
    pub modules: Vec<Module>,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum LoadError {
    #[error("{module} requires {required}, which is not loaded")]
    Missing { module: String, required: String },
    #[error("{name} declared by {first} and by {second}")]
    Twice {
        name: String,
        first: String,
        second: String,
    },
    #[error("{module}: {declaration} uses {ty}, which no module it requires declares")]
    UnknownType {
        module: String,
        declaration: String,
        ty: String,
    },
    #[error("modules require each other in a circle: {modules}")]
    Circle { modules: String },
}

/// Checks the modules against each other and orders them by their requirements. Every name a
/// module declares is in scope for programs; a name declared twice is an error naming both.
pub fn load(modules: Vec<Module>) -> Result<Loaded, LoadError> {
    let ordered = order(modules)?;
    let mut declared: Vec<(String, String, bool)> = Vec::new();
    for module in &ordered {
        for declaration in &module.declarations {
            if let Some((_, first, _)) = declared.iter().find(|(n, _, _)| *n == declaration.name) {
                return Err(LoadError::Twice {
                    name: declaration.name.clone(),
                    first: first.clone(),
                    second: module.name.clone(),
                });
            }
            let is_type = matches!(declaration.kind, Kind::TypeFormer(_));
            declared.push((declaration.name.clone(), module.name.clone(), is_type));
        }
    }
    for module in &ordered {
        check_types(module, &declared)?;
    }
    Ok(Loaded { modules: ordered })
}

/// Every base type a module's declarations mention is declared by the module or one it
/// requires.
fn check_types(module: &Module, declared: &[(String, String, bool)]) -> Result<(), LoadError> {
    let visible = |owner: &str| owner == module.name || module.requires.iter().any(|r| r == owner);
    for declaration in &module.declarations {
        for ty in declaration.named_types() {
            let known = declared
                .iter()
                .any(|(n, owner, is_type)| *is_type && *n == ty && visible(owner));
            if !known {
                return Err(LoadError::UnknownType {
                    module: module.name.clone(),
                    declaration: declaration.name.clone(),
                    ty,
                });
            }
        }
    }
    Ok(())
}

/// Orders modules so that each comes after those it requires.
fn order(mut pending: Vec<Module>) -> Result<Vec<Module>, LoadError> {
    let names: Vec<String> = pending.iter().map(|m| m.name.clone()).collect();
    for module in &pending {
        if let Some(required) = module.requires.iter().find(|r| !names.contains(r)) {
            return Err(LoadError::Missing {
                module: module.name.clone(),
                required: required.clone(),
            });
        }
    }
    let mut ordered: Vec<Module> = Vec::new();
    while !pending.is_empty() {
        let ready = pending.iter().position(|m| {
            m.requires
                .iter()
                .all(|r| ordered.iter().any(|o| &o.name == r))
        });
        match ready {
            Some(i) => ordered.push(pending.remove(i)),
            None => {
                let modules = pending
                    .iter()
                    .map(|m| m.name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ");
                return Err(LoadError::Circle { modules });
            }
        }
    }
    Ok(ordered)
}
