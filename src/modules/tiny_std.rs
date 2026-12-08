//! The native side of `tiny_std` (`modules/tiny_std.nf`, which declares each member): text,
//! whole numbers and floating point numbers, a test of how a native module is written. Each
//! value is a box under the module's seal, so that only this module makes one, holding a box
//! labelled with its kind around a name that spells it: `int: #42`, `float: #1.5`,
//! `text: #hello`. Whole numbers are i64 and wrap around; floating point numbers are f64,
//! spelled as Rust writes them (`#3`, `#0.5`, `#inf`, `#NaN`). Every function gives something
//! for all its declaration takes, except `int` and `float` for a name that spells no number,
//! since no type says which names do. Knows the core's data and how a native module is
//! written; nothing of the surface.

use std::sync::Arc;

use nagelfluh_core::{
    data::{Atom, Atoms, Data, LabelName, Leaf, LeafSet, Token},
    value::Value,
};

use crate::{
    native::{FromData, IntoData, Name, NativeModule},
    parse::key,
};

/// The name of the module, which names its seal.
pub const NAME: &str = "tiny_std";

/// The labels inside the seal, one per kind of value.
const TEXT: &str = "text";
const INT: &str = "int";
const FLOAT: &str = "float";

/// What `int_less` and `float_less` give.
const TRUE: &str = "true";
const FALSE: &str = "false";

/// A text: a name read as characters.
pub struct Text(Arc<str>);

/// A whole number.
pub struct Int(i64);

/// A floating point number.
pub struct Float(f64);

/// The module.
pub fn module() -> NativeModule {
    NativeModule::new(NAME)
        .value("Name", every_name())
        .value("Text", every(TEXT))
        .value("Int", every(INT))
        .value("Float", every(FLOAT))
        .function("text", |name: Name| Text(name.0))
        .function("length", |text: Text| Int(count(text.0.chars().count())))
        .function("int", |name: Name| name.0.parse().ok().map(Int))
        .function("int_add", |a: Int, b: Int| Int(a.0.wrapping_add(b.0)))
        .function("int_sub", |a: Int, b: Int| Int(a.0.wrapping_sub(b.0)))
        .function("int_mul", |a: Int, b: Int| Int(a.0.wrapping_mul(b.0)))
        .function("int_div", |a: Int, b: Int| Int(divided(a.0, b.0)))
        .function("int_less", |a: Int, b: Int| truth(a.0 < b.0))
        .function("float", |name: Name| name.0.parse().ok().map(Float))
        .function("float_add", |a: Float, b: Float| Float(a.0 + b.0))
        .function("float_sub", |a: Float, b: Float| Float(a.0 - b.0))
        .function("float_mul", |a: Float, b: Float| Float(a.0 * b.0))
        .function("float_div", |a: Float, b: Float| Float(a.0 / b.0))
        .function("float_less", |a: Float, b: Float| truth(a.0 < b.0))
        .function("to_float", |a: Int| Float(a.0 as f64))
        .function("floor", |a: Float| Int(a.0.floor() as i64))
}

/// `dividend` divided by `divisor`, rounded towards zero, wrapping around; zero for a divisor
/// of zero, so that division gives something for all it takes.
fn divided(dividend: i64, divisor: i64) -> i64 {
    match divisor {
        0 => 0,
        divisor => dividend.wrapping_div(divisor),
    }
}

/// A count of characters, as a whole number; none is above i64::MAX.
fn count(characters: usize) -> i64 {
    i64::try_from(characters).unwrap_or(i64::MAX)
}

/// `#true` or `#false`.
fn truth(holds: bool) -> Name {
    Name(Arc::from(if holds { TRUE } else { FALSE }))
}

fn seal() -> LabelName {
    LabelName::Sealed(key::native(NAME))
}

/// `‹tiny_std›: kind: #spelled`.
fn sealed(kind: &str, spelled: &str) -> Data {
    let name = Data::leaf(&Leaf::new(Token::name(spelled), 0));
    name.boxed(Some(kind.into())).boxed(Some(seal()))
}

/// The name a value of `kind` is spelled with, when `tuple` is one.
fn spelling<'t>(tuple: &'t [Atom], kind: &str) -> Option<&'t str> {
    let [Atom::Box(Some(label), inside)] = tuple else {
        return None;
    };
    let [Atom::Box(Some(LabelName::Written(written)), spelled)] = &**inside else {
        return None;
    };
    let [Atom::Leaf(Leaf { token, level: 0 })] = &**spelled else {
        return None;
    };
    let Token::Name(name) = token;
    (*label == seal() && &**written == kind).then_some(&**name)
}

/// The type of every value of `kind`.
fn every(kind: &str) -> Value {
    let names = Data::atoms(Atoms::leaves(LeafSet::on(1)));
    Value::known(names.boxed(Some(kind.into())).boxed(Some(seal())))
}

/// The type of every name.
fn every_name() -> Value {
    Value::known(Data::atoms(Atoms::leaves(LeafSet::on(1))))
}

impl FromData for Text {
    fn from_data(tuple: &[Atom]) -> Option<Text> {
        Some(Text(Arc::from(spelling(tuple, TEXT)?)))
    }
}

impl IntoData for Text {
    fn into_data(self) -> Data {
        sealed(TEXT, &self.0)
    }
}

impl FromData for Int {
    fn from_data(tuple: &[Atom]) -> Option<Int> {
        spelling(tuple, INT)?.parse().ok().map(Int)
    }
}

impl IntoData for Int {
    fn into_data(self) -> Data {
        sealed(INT, &self.0.to_string())
    }
}

impl FromData for Float {
    fn from_data(tuple: &[Atom]) -> Option<Float> {
        spelling(tuple, FLOAT)?.parse().ok().map(Float)
    }
}

impl IntoData for Float {
    fn into_data(self) -> Data {
        sealed(FLOAT, &self.0.to_string())
    }
}
