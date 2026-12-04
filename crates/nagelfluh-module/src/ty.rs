//! The smallest representation of a type a declaration needs, as data. The kernel translates it
//! into its own types.

#[derive(Clone, Debug, PartialEq)]
pub enum Type {
    /// `Num, .., Num`: so many numbers.
    Num(usize),
    /// A base type declared by a module (`Sound`), by name; its values are opaque to the
    /// language.
    Named(String),
    /// A function, not dependent.
    Function {
        parameter: Box<Type>,
        result: Box<Type>,
    },
}

impl Type {
    /// So many numbers.
    pub fn num(width: usize) -> Type {
        Type::Num(width)
    }

    /// `parameter -> result`.
    pub fn function(parameter: Type, result: Type) -> Type {
        Type::Function {
            parameter: Box::new(parameter),
            result: Box::new(result),
        }
    }

    /// A module's base type.
    pub fn named(name: &str) -> Type {
        Type::Named(name.to_owned())
    }
}
