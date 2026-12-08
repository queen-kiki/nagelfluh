//! Functions on data written in Rust for one tuple per argument. Each argument is read from its
//! tuple (`FromData`): a `Name`, a `Tuple` as it is, or a type of the module's own. What the
//! function returns is data (`IntoData`), or `Option` of it when it may give nothing (`Gives`). A Rust closure or `fn` of one to three such arguments is
//! a `Pointwise` function, which `NativeModule::function` takes; how it is applied to sets of
//! tuples is `lift.rs`. Knows the core's data; nothing of programs or of the surface.

use std::{fmt::Debug, marker::PhantomData, sync::Arc};

use nagelfluh_core::data::{Atom, Data, Leaf, Token, Tuple};

/// A value of Rust read from one tuple of data.
pub trait FromData: Sized {
    /// The value `tuple` stands for; `None` when it stands for none.
    fn from_data(tuple: &[Atom]) -> Option<Self>;
}

/// A value of Rust as data on level 0.
pub trait IntoData {
    fn into_data(self) -> Data;
}

/// What a function returns: data, or maybe none. A function that gives none for an argument
/// its type takes does not keep its declaration.
pub trait Gives {
    fn given(self) -> Option<Data>;
}

impl<T: IntoData> Gives for T {
    fn given(self) -> Option<Data> {
        Some(self.into_data())
    }
}

impl<T: IntoData> Gives for Option<T> {
    fn given(self) -> Option<Data> {
        self.map(IntoData::into_data)
    }
}

impl IntoData for Data {
    fn into_data(self) -> Data {
        self
    }
}

/// A tuple as it is, its atoms on any level: what a function reads that no other reader
/// fits, a type given as an argument too.
impl FromData for Tuple {
    fn from_data(tuple: &[Atom]) -> Option<Tuple> {
        Some(tuple.to_vec())
    }
}

impl IntoData for Tuple {
    fn into_data(self) -> Data {
        Data::of_tuple(&self)
    }
}

/// A name on level 0, `#hello`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Name(pub Arc<str>);

impl FromData for Name {
    fn from_data(tuple: &[Atom]) -> Option<Name> {
        match tuple {
            [Atom::Leaf(Leaf { token, level: 0 })] => {
                let Token::Name(name) = token;
                Some(Name(name.clone()))
            }
            _ => None,
        }
    }
}

impl IntoData for Name {
    fn into_data(self) -> Data {
        Data::leaf(&Leaf::new(Token::Name(self.0), 0))
    }
}

/// What a function did with one tuple per argument.
#[derive(Clone, PartialEq, Debug)]
pub enum Called {
    /// It gave this.
    Gave(Data),
    /// It gave nothing.
    Nothing,
    /// It cannot read its argument at this position.
    Unread(usize),
}

/// A function on data, applied to one tuple per argument.
pub trait Native: Send + Sync {
    /// How many arguments it takes.
    fn arity(&self) -> usize;

    /// What it does with `tuples`, one per argument.
    fn call(&self, tuples: &[&[Atom]]) -> Called;
}

impl Debug for dyn Native {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "native function of {}", self.arity())
    }
}

/// A Rust function that is a native function: `Fn(A) -> R`, `Fn(A, B) -> R` or
/// `Fn(A, B, C) -> R`, each argument `FromData` and `R` `Gives`. `Arguments` is the tuple of
/// the argument types, which tells the three apart.
pub trait Pointwise<Arguments>: Send + Sync + 'static {
    fn native(self) -> Arc<dyn Native>;
}

/// A Rust function with the types of its arguments.
struct Typed<F, Arguments> {
    function: F,
    arguments: PhantomData<fn(Arguments)>,
}

/// `Pointwise` and `Native` for functions of the arguments named, each with its position.
macro_rules! pointwise {
    ($($position:literal $argument:ident $type:ident),+) => {
        impl<F, R, $($type),+> Native for Typed<F, ($($type,)+)>
        where
            F: Fn($($type),+) -> R + Send + Sync + 'static,
            R: Gives,
            $($type: FromData + 'static),+
        {
            fn arity(&self) -> usize {
                [$($position),+].len()
            }

            fn call(&self, tuples: &[&[Atom]]) -> Called {
                $(
                    let Some($argument) = tuples.get($position).and_then(|t| $type::from_data(t))
                    else {
                        return Called::Unread($position);
                    };
                )+
                match (self.function)($($argument),+).given() {
                    Some(data) => Called::Gave(data),
                    None => Called::Nothing,
                }
            }
        }

        impl<F, R, $($type),+> Pointwise<($($type,)+)> for F
        where
            F: Fn($($type),+) -> R + Send + Sync + 'static,
            R: Gives + 'static,
            $($type: FromData + 'static),+
        {
            fn native(self) -> Arc<dyn Native> {
                Arc::new(Typed {
                    function: self,
                    arguments: PhantomData::<fn(($($type,)+))>,
                })
            }
        }
    };
}

pointwise!(0 a A);
pointwise!(0 a A, 1 b B);
pointwise!(0 a A, 1 b B, 2 c C);
