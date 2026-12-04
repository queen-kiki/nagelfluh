//! The smallest representation of a type a declaration needs, as data. The kernel translates it
//! into its own types; a computed typing rule receives and returns these.

/// A width: a literal, or a variable a declaration's typing rule names.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Width {
    Literal(u32),
    Variable(String),
}

/// A labelled field of a record type.
#[derive(Clone, Debug, PartialEq)]
pub struct Field {
    pub label: String,
    pub ty: Type,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Type {
    Nat,
    Bool,
    /// `Num n`: n floats.
    Num(Width),
    /// A base type declared by a module (`Sound`, `Curve n`), by name, with its width arguments.
    Named {
        name: String,
        arguments: Vec<Width>,
    },
    /// A function, not dependent.
    Function {
        parameter: Box<Type>,
        result: Box<Type>,
    },
    /// A record: labelled fields in order.
    Record(Vec<Field>),
    /// `{A}`.
    Boxed(Box<Type>),
}

impl Type {
    /// `Num n` for a literal width.
    pub fn num(width: u32) -> Type {
        Type::Num(Width::Literal(width))
    }

    /// `parameter -> result`.
    pub fn function(parameter: Type, result: Type) -> Type {
        Type::Function {
            parameter: Box::new(parameter),
            result: Box::new(result),
        }
    }

    /// A base type without arguments.
    pub fn named(name: &str) -> Type {
        Type::Named {
            name: name.to_owned(),
            arguments: Vec::new(),
        }
    }

    /// The names of the base types this type mentions, for checking requirements.
    pub fn named_types(&self, into: &mut Vec<String>) {
        match self {
            Type::Named { name, .. } => into.push(name.clone()),
            Type::Function { parameter, result } => {
                parameter.named_types(into);
                result.named_types(into);
            }
            Type::Record(fields) => fields.iter().for_each(|f| f.ty.named_types(into)),
            Type::Boxed(inner) => inner.named_types(into),
            Type::Nat | Type::Bool | Type::Num(_) => {}
        }
    }
}
