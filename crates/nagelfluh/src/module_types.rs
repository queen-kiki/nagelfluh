//! Between the types of modules (`nagelfluh_module::Type`, plain data) and the kernel's types
//! (values). A base type a module declares is a `NamedType`. Knows the kernel and the glue
//! crate, nothing of any particular module.

use std::{
    fmt::{self, Formatter},
    sync::Arc,
};

use nagelfluh_module::{Field, Type, Width};

use crate::kernel::{
    BoolType, Boxed, Checker, Closure, Hint, Int, Labelled, NatType, NumType, Pi, Symbol, Term,
    Tup, TypeError, literal_width, nat_type, type_sort,
};

/// A base type declared by a module: its name, and its width arguments (`Curve 4`).
#[derive(Clone, Debug)]
pub struct NamedType {
    pub name: Arc<str>,
}

impl PartialEq for NamedType {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
    }
}

impl Symbol for NamedType {
    type Children = Vec<Term>;

    fn display(&self, widths: &Vec<Term>, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.name)?;
        widths.iter().try_for_each(|w| write!(f, " {w}"))
    }

    fn infer(&self, widths: &Vec<Term>, cx: &mut Checker) -> Result<Term, TypeError> {
        for width in widths {
            cx.check(width, &nat_type())?;
        }
        Ok(type_sort())
    }
}

/// Translates types both ways for one typing rule's call. A width that is not a literal becomes
/// a variable named as it prints, and comes back as the same kernel term.
#[derive(Default)]
pub struct Bridge {
    variables: Vec<(String, Term)>,
}

impl Bridge {
    /// The module type of a kernel type value, if it has one.
    pub fn to_module(&mut self, ty: &Term, cx: &Checker) -> Option<Type> {
        if ty.get::<NatType>().is_some() {
            return Some(Type::Nat);
        }
        if ty.get::<BoolType>().is_some() {
            return Some(Type::Bool);
        }
        if let Some((_, [width])) = ty.get::<NumType>() {
            return Some(Type::Num(self.width(width, cx)));
        }
        if let Some((named, widths)) = ty.get::<NamedType>() {
            let arguments = widths.iter().map(|w| self.width(w, cx)).collect();
            return Some(Type::Named {
                name: named.name.to_string(),
                arguments,
            });
        }
        if let Some((_, [inner])) = ty.get::<Boxed>() {
            return Some(Type::Boxed(Box::new(self.to_module(inner, cx)?)));
        }
        if let Some((_, elements)) = ty.get::<Tup>() {
            let fields = elements.iter().map(|e| {
                let (labelled, [inner]) = e.get::<Labelled>()?;
                let ty = self.to_module(inner, cx)?;
                Some(Field {
                    label: labelled.label.to_string(),
                    ty,
                })
            });
            return fields.collect::<Option<Vec<_>>>().map(Type::Record);
        }
        None
    }

    fn width(&mut self, width: &Term, cx: &Checker) -> Width {
        if let Some(literal) = literal_width(width) {
            return Width::Literal(literal as u32);
        }
        let name = cx.show(width);
        if !self.variables.iter().any(|(n, _)| *n == name) {
            self.variables.push((name.clone(), width.clone()));
        }
        Width::Variable(name)
    }

    fn kernel_width(&self, width: &Width) -> Option<Term> {
        match width {
            Width::Literal(n) => Some(Term::new(Int(i64::from(*n)), ())),
            Width::Variable(name) => self
                .variables
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, t)| t.clone()),
        }
    }

    /// The kernel type value of a module type.
    pub fn to_kernel(&self, ty: &Type) -> Option<Term> {
        Some(match ty {
            Type::Nat => nat_type(),
            Type::Bool => Term::new(BoolType, ()),
            Type::Num(width) => Term::new(NumType, [self.kernel_width(width)?]),
            Type::Named { name, arguments } => {
                let widths = arguments
                    .iter()
                    .map(|w| self.kernel_width(w))
                    .collect::<Option<_>>()?;
                Term::new(
                    NamedType {
                        name: name.as_str().into(),
                    },
                    widths,
                )
            }
            Type::Function { parameter, result } => {
                let codomain = Term::new(
                    Closure(Hint::default()),
                    (self.to_kernel(result)?, Vec::new()),
                );
                Term::new(Pi::default(), (self.to_kernel(parameter)?, codomain))
            }
            Type::Record(fields) => {
                let fields = fields
                    .iter()
                    .map(|f| {
                        let label = Labelled {
                            label: f.label.as_str().into(),
                            hint: Hint::default(),
                        };
                        Some(Term::new(label, [self.to_kernel(&f.ty)?]))
                    })
                    .collect::<Option<Vec<_>>>()?;
                Term::new(Tup, fields)
            }
            Type::Boxed(inner) => Term::new(Boxed::default(), [self.to_kernel(inner)?]),
        })
    }
}
