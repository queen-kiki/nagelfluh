//! Printing a value of the core as surface syntax. Data is written by the core; a function
//! with its body, the program written back with the names its binders were written with, and
//! what it captured as its value when that is data, else by the name it was bound by. The
//! text is written with more parentheses than needed and then formatted (`format.rs`), which
//! drops them. `print_type` writes a checked type as people read one. Where a value has no
//! syntax `..` stands in, and the text does not read back. Over 300 lines: a value, a type
//! and a program each written, an arm per former.

use std::sync::Arc;

use nagelfluh_core::{
    data::{Atom, Data, Kind, Leaf, Level, Names, Token},
    deep,
    program::Program,
    run::run,
    value::{Closure, Environment, Value},
};

use super::format::format_value;

/// Wide enough that a value is written on one line.
const ONE_LINE: usize = usize::MAX / 2;

/// What stands in for what has no syntax.
const ELIDED: &str = "..";

/// The most tuples a type is read as a value of: such a type shows its literals as their
/// base types.
const MAX_SHOWN_TUPLES: usize = 64;

/// Writes `value` in surface syntax on one line, where it can be read back.
pub fn print(value: &Value) -> String {
    print_lines(value, ONE_LINE)
}

/// Writes `value` in surface syntax laid out to `width`.
pub fn print_lines(value: &Value, width: usize) -> String {
    laid_out(value_text(value, &Names::default()), width)
}

/// `print`, the parts that have a name in `names` written by it: the names in scope where the
/// value is (`Parsed::result_names`). The value as a whole is written out, never as a name.
pub fn print_with(value: &Value, names: &Names) -> String {
    let names = match value {
        Value::Data { data, .. } => names.except(data),
        _ => names.clone(),
    };
    laid_out(value_text(value, &names), ONE_LINE)
}

/// `print`, cut to `most` characters and marked with `…` when cut: for a line of text.
pub fn print_cut(value: &Value, most: usize) -> String {
    print_cut_with(value, most, &Names::default())
}

/// `print_with`, cut to `most` characters and marked with `…` when cut.
pub fn print_cut_with(value: &Value, most: usize, names: &Names) -> String {
    let text = print_with(value, names);
    match text.char_indices().nth(most) {
        Some((end, _)) => format!("{}…", &text[..end]),
        None => text,
    }
}

/// Writes the checked type `value` as people read a type (`type_text`), on one line.
pub fn print_type(value: &Value) -> String {
    print_type_lines(value, ONE_LINE)
}

/// `print_type` laid out to `width`.
pub fn print_type_lines(value: &Value, width: usize) -> String {
    laid_out(type_text(value, &Names::default()), width)
}

/// `print_type`, the pieces that have a name in `names` written by it: the names in scope
/// where the type is (`Parsed::names`).
pub fn print_type_with(value: &Value, names: &Names) -> String {
    laid_out(type_text(value, names), ONE_LINE)
}

/// `text` formatted to `width`; as it is when it does not read back.
fn laid_out(text: String, width: usize) -> String {
    format_value(&text, width).unwrap_or(text)
}

fn is_any(data: &Data) -> bool {
    data.is_anything().unwrap_or(false)
}

fn data_text(data: &Data) -> String {
    named_text(data, &Names::default())
}

/// `data`, its pieces that have a name in `names` written by it.
fn named_text(data: &Data, names: &Names) -> String {
    match is_any(data) {
        true => "Any".to_owned(),
        false => {
            let simplified = data.simplified().unwrap_or_else(|_| data.clone());
            format!("({})", simplified.written_with(names))
        }
    }
}

fn value_text(value: &Value, names: &Names) -> String {
    deep(|| match value {
        Value::Data { data, .. } => named_text(data, names),
        Value::Pair(first, second) => format!(
            "({}, {})",
            value_text(first, names),
            value_text(second, names)
        ),
        Value::Box {
            label: Some(label),
            content,
        } => format!("({label}: {})", value_text(content, names)),
        Value::Box {
            label: None,
            content,
        } => format!("{{{}}}", value_text(content, names)),
        Value::Alternatives(first, second) => {
            format!(
                "({} | {})",
                value_text(first, names),
                value_text(second, names)
            )
        }
        // What may be nothing, as it would be written: the value, or nothing.
        Value::Maybe(inside) => format!("({} | !)", value_text(inside, names)),
        Value::Closure(closure) => closure_text(closure),
        // A function restricted to a type: a lambda on the domain it is restricted to, else
        // as it comes about, `f :: T`.
        Value::Cast { function, to } => match (restricted_closure(function), value.domain()) {
            (Some(closure), Ok(domain)) => closure_text_on(closure, &domain),
            _ => format!(
                "({} :: {})",
                value_text(function, names),
                value_text(&to.shifted(1), names)
            ),
        },
        Value::Arrow { from, to } => {
            format!("({} -> {})", value_text(from, names), value_text(to, names))
        }
        // Some function of a type is known by its type only.
        Value::Some(of) => value_text(&of.shifted(1), names),
    })
}

/// The lambda a restricted function is made of, through every restriction around it.
fn restricted_closure(function: &Value) -> Option<&Closure> {
    match function {
        Value::Closure(closure) => Some(closure),
        Value::Cast { function, .. } => restricted_closure(function),
        _ => None,
    }
}

/// `(x :: D) => body`, the lambda of `closure` on the domain `domain`, which it takes.
fn closure_text_on(closure: &Closure, domain: &Value) -> String {
    let restricted = Closure {
        domain: domain.clone(),
        ..closure.clone()
    };
    closure_text(&restricted)
}

/// `(x :: D) => body`: the domain as it is written, one level above what the function takes.
fn closure_text(closure: &Closure) -> String {
    let mut writer = Writer {
        names: vec![closure.parameter.0.clone()],
        environment: &closure.environment,
    };
    let body = writer.text(&closure.body);
    let parameter = &closure.parameter.0;
    match &closure.domain {
        Value::Data { data, .. } if is_any(data) => {
            format!("({parameter} => {body})")
        }
        domain => format!(
            "(({parameter} :: {}) => {body})",
            value_text(&domain.shifted(1), &Names::default())
        ),
    }
}

/// A checked type as people read one: the type of a literal, `1@1`, as the base type that
/// holds it, `Num`; a function over types as the arrow from the type of its parameter to the
/// type of its result, `Num -> Num`. Inside records too.
fn type_text(value: &Value, names: &Names) -> String {
    deep(|| match value {
        Value::Data { data, .. } => named_text(&literals_as_types(data), names),
        Value::Pair(first, second) => format!(
            "({}, {})",
            type_text(first, names),
            type_text(second, names)
        ),
        Value::Box {
            label: Some(label),
            content,
        } => format!("({label}: {})", type_text(content, names)),
        Value::Box {
            label: None,
            content,
        } => format!("{{{}}}", type_text(content, names)),
        Value::Alternatives(..) => alternatives_type_text(value, names),
        Value::Maybe(inside) => format!("({} | !)", type_text(inside, names)),
        Value::Arrow { from, to } => {
            format!("({} -> {})", type_text(from, names), type_text(to, names))
        }
        Value::Closure(_) | Value::Cast { .. } => arrow_text(value, names),
        Value::Some(of) => type_text(of, names),
    })
}

/// Alternatives as a type: functions that give one type are one arrow from what any of them
/// takes, `(A | B) -> R`; the other alternatives as they are.
fn alternatives_type_text(value: &Value, names: &Names) -> String {
    let mut parts = Vec::new();
    flattened(value, &mut parts);
    let mut arrows: Vec<(String, Value)> = Vec::new();
    let mut others = Vec::new();
    for part in parts {
        let arrow = part
            .is_function()
            .then(|| Some((part.domain().ok()?, result_type(part)?)));
        match arrow.flatten() {
            Some((domain, result)) => {
                let result = type_text(&result, names);
                match arrows.iter_mut().find(|(given, _)| *given == result) {
                    Some((_, taken)) => *taken = taken.clone().sum(domain),
                    None => arrows.push((result, domain)),
                }
            }
            None => others.push(type_text(part, names)),
        }
    }
    let arrows = arrows
        .into_iter()
        .map(|(result, domain)| format!("({} -> {result})", type_text(&domain, names)));
    let all: Vec<String> = others.into_iter().chain(arrows).collect();
    match all.as_slice() {
        [one] => one.clone(),
        _ => format!("({})", all.join(" | ")),
    }
}

/// The alternatives of `value`, each once, into `parts`.
fn flattened<'v>(value: &'v Value, parts: &mut Vec<&'v Value>) {
    match value {
        Value::Alternatives(first, second) => {
            flattened(first, parts);
            flattened(second, parts);
        }
        other => parts.push(other),
    }
}

/// A function of a checked type, which is over types, as the arrow from the type it takes to
/// the type it gives for it; as its value when that is not to be had.
fn arrow_text(function: &Value, names: &Names) -> String {
    match (function.domain(), result_type(function)) {
        (Ok(domain), Some(result)) => {
            format!(
                "({} -> {})",
                type_text(&domain, names),
                type_text(&result, names)
            )
        }
        _ => value_text(function, names),
    }
}

/// What a function of a checked type gives for the type it takes: the function on some value
/// of its domain. `None` when that run stops.
pub fn result_type(function: &Value) -> Option<Value> {
    let call = Program::Apply {
        function: Arc::new(Program::Variable(0)),
        argument: Arc::new(Program::Variable(1)),
    };
    let parameter = function.domain().ok()?.bounded().ok()?;
    let ran = run(&call, &[parameter, function.clone()]);
    ran.ok().map(|ran| ran.value)
}

/// `data` with each number and text in it as the base type that holds it, when it is few
/// tuples; a type that holds more is as it is.
fn literals_as_types(data: &Data) -> Data {
    let Ok(Some(tuples)) = data.tuples(MAX_SHOWN_TUPLES) else {
        return data.clone();
    };
    let shown = tuples.iter().map(|tuple| tuple_as_type(tuple));
    shown.fold(Data::nothing(), |all, tuple| all.sum(&tuple))
}

fn tuple_as_type(tuple: &[Atom]) -> Data {
    deep(|| {
        let atoms = tuple.iter().map(|atom| match atom {
            Atom::Leaf(leaf) => leaf_as_type(leaf),
            Atom::Box(label, content) => tuple_as_type(content).boxed(label.clone()),
        });
        atoms.fold(Data::unit(), |tuple, atom| {
            tuple.tuple(&atom).expect("one tuple is one alternative")
        })
    })
}

fn leaf_as_type(leaf: &Leaf) -> Data {
    match leaf.token {
        Token::Number(_) => Data::kinds(&[Kind::Whole, Kind::Fraction], leaf.level),
        Token::Text(_) => Data::kinds(&[Kind::Text], leaf.level),
        Token::Name(_) => Data::leaf(leaf),
    }
}

/// Writes a program back. `names` are the binders around what is being written, inside the
/// function it is the body of, innermost last; a variable past them is one the function
/// captured, in `environment`.
struct Writer<'e> {
    names: Vec<Arc<str>>,
    environment: &'e Environment,
}

impl Writer<'_> {
    /// Over 60 lines: one arm per former.
    fn text(&mut self, program: &Program) -> String {
        deep(|| match program {
            Program::Variable(index) => self.variable(*index),
            Program::Constant(data) => data_text(data),
            Program::Tuple(first, second) => {
                format!("({}, {})", self.text(first), self.text(second))
            }
            Program::Sum(first, second) => {
                format!("({} | {})", self.text(first), self.text(second))
            }
            Program::Meet(first, second) => {
                format!("({} & {})", self.text(first), self.text(second))
            }
            Program::Fit { value, to } => {
                format!("({} :: {})", self.text(value), self.text(&lifted(to)))
            }
            Program::Boxed {
                label: Some(label),
                content,
            } => format!("({label}: {})", self.text(content)),
            Program::Boxed {
                label: None,
                content,
            } => format!("{{{}}}", self.text(content)),
            Program::Unbox { label: None, of } => format!("(unbox {})", self.text(of)),
            Program::Unbox { label: Some(_), .. } => ELIDED.to_owned(),
            Program::Get { label, of } => format!("{}.{label}", self.text(of)),
            Program::Project { index, of } => format!("{}.{index}", self.text(of)),
            Program::Many(of) => format!("({})*", self.text(of)),
            Program::Moved { by, of } => moved_text(*by, self.text(of)),
            Program::Operate {
                operator,
                arguments,
                ..
            } => {
                let arguments: Vec<String> = arguments.iter().map(|a| self.text(a)).collect();
                operation_text(operator.0.name(), &arguments)
            }
            Program::Recursive { name, description } => {
                let description = self.under(&name.0, description);
                format!("(μ {}. {description})", name.0)
            }
            Program::Define { name, value, body } => {
                let value = self.text(value);
                let body = self.under(&name.0, body);
                format!("(let {} = {value}; {body})", name.0)
            }
            Program::Lambda {
                parameter,
                domain,
                body,
            } => {
                let any = matches!(unplaced(domain), Program::Constant(data) if is_any(data));
                let domain = self.text(&lifted(domain));
                let body = self.under(&parameter.0, body);
                match any {
                    true => format!("({} => {body})", parameter.0),
                    false => format!("(({} :: {domain}) => {body})", parameter.0),
                }
            }
            Program::Arrow { from, to } => format!("({} -> {})", self.text(from), self.text(to)),
            Program::Apply { function, argument } => self.application(function, argument),
            Program::Fold { function, of } => {
                format!("(fold {} {})", self.text(function), self.text(of))
            }
            Program::At(_, inside) => self.text(inside),
        })
    }

    /// `program` with `name` bound around it.
    fn under(&mut self, name: &Arc<str>, program: &Program) -> String {
        self.names.push(name.clone());
        let text = self.text(program);
        self.names.pop();
        text
    }

    /// A variable: the name of its binder inside the function; one the function captured as
    /// its value when that is data, else by the name it was bound by around the function.
    fn variable(&self, index: usize) -> String {
        if let Some(name) = self.names.iter().rev().nth(index) {
            return name.to_string();
        }
        let captured = index - self.names.len();
        let environment = self.environment;
        match (environment.lookup(captured), environment.name_of(captured)) {
            (Some(Value::Data { data, .. }), _) => data_text(data),
            (_, Some(name)) => name.to_owned(),
            (Some(Value::Closure(closure)), None) => {
                operator_of(closure).unwrap_or(ELIDED).to_owned()
            }
            (_, None) => ELIDED.to_owned(),
        }
    }

    /// `f a b`
    fn application(&mut self, function: &Program, argument: &Program) -> String {
        let mut applied = vec![argument];
        let mut head = unplaced(function);
        while let Program::Apply { function, argument } = head {
            applied.push(argument);
            head = unplaced(function);
        }
        applied.reverse();
        let arguments: Vec<String> = applied.iter().map(|a| self.text(a)).collect();
        let head = self.text(head);
        operation_text(&head, &arguments)
    }
}

/// The name of the operation a function of the host is made around.
fn operator_of(closure: &Closure) -> Option<&str> {
    let mut body: &Program = &closure.body;
    while let Program::Lambda { body: inside, .. } = body {
        body = inside;
    }
    match body {
        Program::Operate { operator, .. } => Some(operator.0.name()),
        _ => None,
    }
}

/// `name` applied to its arguments.
fn operation_text(name: &str, arguments: &[String]) -> String {
    format!("({name} {})", arguments.join(" "))
}

fn unplaced(program: &Program) -> &Program {
    match program {
        Program::At(_, inside) => unplaced(inside),
        program => program,
    }
}

/// `program` one level up: what a domain or an ascribed type was written as.
fn lifted(program: &Program) -> Program {
    match unplaced(program) {
        Program::Moved { by: -1, of } => of.as_ref().clone(),
        Program::Constant(data) => Program::Constant(data.shifted(1)),
        other => Program::Moved {
            by: 1,
            of: Arc::new(other.clone()),
        },
    }
}

fn moved_text(by: Level, of: String) -> String {
    let word = if by > 0 { "lift" } else { "lower" };
    (0..by.unsigned_abs()).fold(of, |inside, _| format!("({word} {inside})"))
}
