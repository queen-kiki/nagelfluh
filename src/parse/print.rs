//! Printing a kernel value back as surface syntax: the value as a syntax tree, which the
//! formatter writes (`format.rs`). A function prints with its body, the program written back
//! with the names it kept (`Scope`, the names of definitions); what it captured prints as the
//! name it was read by when that name stands for one value in the run, else as the value. A
//! function over types, its domain the lift of what it takes, prints as an arrow [11.1]. The
//! builtins of the operators print as operators. `print_type` writes a checked type as people
//! read one. Where a name was not kept, or an atom has no syntax, `..` stands in, and the text
//! no longer reads back.

use std::borrow::Cow;

use crate::kernel::{
    Atom, BaseType, Boxed, Builtin, Closure, Fold, IntType, Literal, Many, Named, Nat, NatTree,
    Number, Program, Repeated, Scope, Sum, Term, Text, Tuple, Unbox, Within, alternatives,
    anything, arrow, boxed, levels, lift, lower_normal_form, num_type, sum, text_type, tuple,
};

use super::{
    REPETITION,
    format::written,
    grammar::{Ast, BINARY, NEGATION, Qualifier, Statement, parenthesized},
};

/// Wide enough that a value is written on one line.
const ONE_LINE: usize = usize::MAX / 2;

/// What stands in for what has no syntax.
const ELIDED: &str = "..";

/// Writes `term` in surface syntax on one line, where it can be read back.
pub fn print(term: &Term) -> String {
    written(&term_syntax(term), ONE_LINE)
}

/// Writes `term` in surface syntax laid out to `width`.
pub fn print_lines(term: &Term, width: usize) -> String {
    written(&term_syntax(term), width)
}

/// `print`, cut to `most` characters and marked with `…` when cut: for a line of text.
pub fn print_cut(term: &Term, most: usize) -> String {
    let text = print(term);
    match text.char_indices().nth(most) {
        Some((end, _)) => format!("{}…", &text[..end]),
        None => text,
    }
}

/// Writes the checked type `term` as people read a type (`type_shown`), on one line.
pub fn print_type(term: &Term) -> String {
    print(&type_shown(term))
}

/// `print_type` laid out to `width`.
pub fn print_type_lines(term: &Term, width: usize) -> String {
    print_lines(&type_shown(term), width)
}

/// A checked type as people read one: the type of a literal, `1@1`, as the base type that holds
/// it, `Num`; a function over types as the arrow from the type of its parameter to the type of
/// its result, `Num -> Num`. Inside boxes too; any other atom as it is.
fn type_shown(term: &Term) -> Term {
    let words: Option<Vec<Term>> = alternatives(term)
        .iter()
        .map(|word| tuple(&word.iter().map(atom_type_shown).collect::<Vec<_>>()).ok())
        .collect();
    words
        .and_then(|words| sum(&words).ok())
        .unwrap_or_else(|| term.clone())
}

fn atom_type_shown(atom: &Term) -> Term {
    if let Some((literal, ())) = atom.get::<Literal<Number>>() {
        return num_type(literal.level);
    }
    if let Some((literal, ())) = atom.get::<Literal<Text>>() {
        return text_type(literal.level);
    }
    if let Some((Boxed, inside)) = atom.get::<Boxed>() {
        let shown: Vec<Term> = inside.iter().map(atom_type_shown).collect();
        if let Ok(shown) = tuple(&shown).and_then(|content| boxed(&content)) {
            return shown;
        }
    }
    if let Some((closure, ())) = atom.get::<Closure>()
        && let Some(shown) = arrow_shown(closure)
    {
        return shown;
    }
    atom.clone()
}

/// A function of a checked type, which is over types, as the arrow from the type of its
/// parameter, its domain one level down, to the type of its result on it; `None` when that is
/// not to be had.
fn arrow_shown(closure: &Closure) -> Option<Term> {
    let parameter = lower_normal_form(&closure.domain)?;
    let result = closure.result_on(&parameter).ok()?;
    arrow(&type_shown(&parameter), &type_shown(&result)).ok()
}

/// Whether `domain`, a function's printed `down` levels below where it is, takes types: each of
/// its atoms is on level `down + 2` or more. Such a function reads as an arrow [11.1].
fn takes_types(domain: &Term, down: u32) -> bool {
    let words = alternatives(domain);
    let mut atoms = words.iter().flatten().peekable();
    atoms.peek().is_some()
        && atoms.all(|atom| atom_level(atom).is_some_and(|level| level >= down + 2))
}

/// The lowest level an atom is on, a function one level below its domain; `None` for what is on
/// no level.
fn atom_level(atom: &Term) -> Option<u32> {
    if let Some((closure, ())) = atom.get::<Closure>() {
        let words = alternatives(&closure.domain);
        let domain: Option<Vec<u32>> = words.iter().flatten().map(atom_level).collect();
        return domain?.into_iter().min()?.checked_sub(1);
    }
    levels(atom).into_iter().min()
}

/// A normal form: a sum of alternatives, each a tuple or one atom (`alternatives.rs`), read
/// from its own nodes so that the syntax borrows its names.
fn term_syntax(term: &Term) -> Ast<'_> {
    term_syntax_at(term, 0).expect("every atom has syntax on its own level")
}

/// `term` as syntax `down` levels below where it is, every level lowered by `down`; `None` when
/// an atom has nothing so far down. What a lifted domain takes is its syntax one level down.
fn term_syntax_at(term: &Term, down: u32) -> Option<Ast<'_>> {
    match term.get::<Sum>() {
        Some((Sum, alternatives)) => {
            let words = alternatives.iter().map(|word| word_syntax(word, down));
            Some(Ast::Sum(words.collect::<Option<_>>()?))
        }
        None => word_syntax(term, down),
    }
}

/// One alternative: a tuple of atoms, or one atom.
fn word_syntax(word: &Term, down: u32) -> Option<Ast<'_>> {
    match word.get::<Tuple>() {
        Some((Tuple, atoms)) => atoms_syntax(atoms, down),
        None => atom_syntax(word, down),
    }
}

fn atoms_syntax(atoms: &[Term], down: u32) -> Option<Ast<'_>> {
    match atoms {
        [] => Some(Ast::Tuple(Vec::new(), true)),
        [atom] => atom_syntax(atom, down),
        atoms => {
            let parts = atoms.iter().map(|atom| atom_syntax(atom, down));
            Some(Ast::Tuple(parts.collect::<Option<_>>()?, false))
        }
    }
}

/// One atom `down` levels below its own; what is on no level is the same at every level.
fn atom_syntax(atom: &Term, down: u32) -> Option<Ast<'_>> {
    let lowered = |level: u32| level.checked_sub(down);
    if let Some((Boxed, inside)) = atom.get::<Boxed>() {
        return boxed_syntax(inside, down);
    }
    if let Some((named, ())) = atom.get::<Named>() {
        return Some(Ast::Bare(&named.name, lowered(named.level)?));
    }
    if let Some((literal, ())) = atom.get::<Literal<Number>>() {
        let written = Cow::Owned(literal.value.to_string());
        let level = lowered(literal.level)?;
        return Some(Ast::Number(literal.value.0, level, written, 0..0));
    }
    if let Some((literal, ())) = atom.get::<Literal<Text>>() {
        let level = lowered(literal.level)?;
        return Some(Ast::Text(literal.value.0.to_string(), level, 0..0));
    }
    if let Some((base, ())) = atom.get::<BaseType<Number>>() {
        return Some(family("Num", Some(lowered(base.level)?), 1));
    }
    if let Some((base, ())) = atom.get::<BaseType<Text>>() {
        return Some(family("Text", Some(lowered(base.level)?), 1));
    }
    if let Some((int, ())) = atom.get::<IntType>() {
        return Some(family("Int", Some(lowered(int.level)?), 1));
    }
    if let Some((tree, ())) = atom.get::<NatTree>() {
        return Some(family("NatTree", Some(lowered(tree.level)?), 1));
    }
    if let Some((found, ())) = atom.get::<Atom>() {
        let level = match found.level {
            Some(level) => Some(lowered(level)?),
            None => None,
        };
        return Some(family("Atom", level, u32::MAX));
    }
    if let Some((Repeated, content)) = atom.get::<Repeated>() {
        return Some(match content.get::<Atom>() {
            Some((found, ())) if found.level.is_none() => Ast::Name("Any", 0..0),
            _ => Ast::Operator(REPETITION, 0..0, vec![term_syntax_at(content, down)?]),
        });
    }
    if let Some((closure, ())) = atom.get::<Closure>() {
        return closure_syntax(closure, down);
    }
    if let Some((builtin, held)) = atom.get::<Builtin>() {
        return applied(builtin.primitive.name(), held, down);
    }
    if let Some((Fold, held)) = atom.get::<Fold>() {
        return applied("fold", held, down);
    }
    if let Some((Within, held)) = atom.get::<Within>() {
        return applied("within", held, down);
    }
    for (found, name) in [
        (atom.get::<Nat>().is_some(), "nat"),
        (atom.get::<Unbox>().is_some(), "unbox"),
        (atom.get::<Many>().is_some(), "many"),
    ] {
        if found {
            return Some(Ast::Name(name, 0..0));
        }
    }
    Some(Ast::Name(ELIDED, 0..0))
}

/// `name`, or `name@level` when the level is not `plain`; `name` alone with no level.
fn family(name: &'static str, level: Option<u32>, plain: u32) -> Ast<'static> {
    match level {
        Some(level) if level != plain => Ast::Levelled(name, level, 0..0),
        _ => Ast::Name(name, 0..0),
    }
}

/// `{a, b}`, or `l: a, b` for a box that starts with a label on level 0 or 1; `down` levels
/// below where it is.
fn boxed_syntax(inside: &[Term], down: u32) -> Option<Ast<'_>> {
    if let Some((first, rest)) = inside.split_first()
        && let Some((named, ())) = first.get::<Named>()
        && named.level.checked_sub(down)? <= 1
    {
        let rest = atoms_syntax(rest, down)?;
        return Some(Ast::Field(&named.name, Box::new(rest), 0..0, false));
    }
    Some(Ast::Boxed(Box::new(atoms_syntax(inside, down)?)))
}

/// The function `name` holding the arguments `held`, `down` levels below.
fn applied<'t>(name: &'t str, held: &'t [Term], down: u32) -> Option<Ast<'t>> {
    held.iter()
        .try_fold(Ast::Name(name, 0..0), |function, argument| {
            let argument = term_syntax_at(argument, down)?;
            Some(Ast::Apply(Box::new(function), Box::new(argument), 0..0))
        })
}

/// A function with its body, `down` levels below where it is. One over types, its domain the lift
/// of what it takes, is written as an arrow [11.1], its domain one level down.
fn closure_syntax(closure: &Closure, down: u32) -> Option<Ast<'_>> {
    let names: Vec<&str> = closure.scope.0.names.iter().map(|name| &**name).collect();
    let parameter = names.last().copied().filter(|name| !name.is_empty());
    let reads_parameter = closure.body.mentions(0);
    let body = match (parameter, reads_parameter) {
        (None, true) => Ast::Name(ELIDED, 0..0),
        _ => program_syntax(&closure.body, &names, down)?,
    };
    if takes_types(&closure.domain, down)
        && let Some(taken) = term_syntax_at(&closure.domain, down + 1)
    {
        return Some(arrow_syntax(parameter, reads_parameter, taken, body));
    }
    // An arrow over what is its own lift, `Any -> B`, takes its domain as it is.
    if parameter.is_none()
        && !reads_parameter
        && lift(&closure.domain).is_ok_and(|lifted| lifted == closure.domain)
    {
        let taken = term_syntax_at(&closure.domain, down)?;
        return Some(arrow_syntax(None, false, taken, body));
    }
    let domain = match closure.domain == anything() {
        true => None,
        false => Some(Box::new(parenthesized(term_syntax_at(
            &closure.domain,
            down,
        )?))),
    };
    Some(Ast::Lambda {
        parameter: parameter.unwrap_or("_"),
        domain,
        body: Box::new(body),
        span: 0..0,
        arrow: false,
        domain_span: None,
    })
}

/// `(x :: A) -> B`, the domain `taken` being `A`; `A -> B` when the body does not read the
/// parameter.
fn arrow_syntax<'t>(
    parameter: Option<&'t str>,
    reads_parameter: bool,
    taken: Ast<'t>,
    body: Ast<'t>,
) -> Ast<'t> {
    let parameter = match reads_parameter {
        true => parameter.unwrap_or("_"),
        false => "",
    };
    Ast::Lambda {
        parameter,
        domain: Some(Box::new(taken)),
        body: Box::new(body),
        span: 0..0,
        arrow: true,
        domain_span: None,
    }
}

/// `program` as syntax `down` levels below where it is, its variables named from `names`,
/// innermost last.
fn program_syntax<'t>(program: &'t Program, names: &[&'t str], down: u32) -> Option<Ast<'t>> {
    let syntax = |inside: &'t Program| program_syntax(inside, names, down).map(Box::new);
    Some(match program {
        Program::Variable(index) => {
            let name = names.len().checked_sub(1 + index).map(|at| names[at]);
            Ast::Name(name.unwrap_or(ELIDED), 0..0)
        }
        Program::Constant(term) => term_syntax_at(term, down)?,
        Program::Captured { value, name } => match &name.0 {
            Some(name) => Ast::Name(name, 0..0),
            None => term_syntax_at(value, down)?,
        },
        Program::Tuple(parts) => Ast::Tuple(parts_syntax(parts, names, down)?, true),
        Program::Sum(parts) => Ast::Sum(parts_syntax(parts, names, down)?),
        Program::Boxed(inside) => Ast::Boxed(syntax(inside)?),
        Program::Lift(inside) => Ast::Lift(syntax(inside)?),
        Program::Project(inside, position) => Ast::Project(syntax(inside)?, *position, 0..0),
        Program::Get(inside, label) => Ast::Get(syntax(inside)?, label, None, 0..0),
        Program::GetAt(inside, label, level) => {
            let level = level.checked_sub(down)?;
            Ast::Get(syntax(inside)?, label, Some(level), 0..0)
        }
        Program::Field { name, content, .. } => Ast::Field(name, syntax(content)?, 0..0, false),
        Program::Apply(function, argument) => application_syntax(function, argument, names, down)?,
        Program::Define { value, body, name } => {
            let statement = Statement {
                name: &name.0,
                span: 0..0,
                value: program_syntax(value, names, down)?,
                value_span: 0..0,
                whole: 0..0,
                qualifier: Qualifier::Public,
            };
            let inner: Vec<&str> = names.iter().copied().chain([&*name.0]).collect();
            let body = program_syntax(body, &inner, down)?;
            Ast::Define(Box::new(statement), Box::new(body))
        }
        Program::Lambda {
            domain,
            body,
            scope,
        } => lambda_syntax(domain, body, scope, names, down)?,
        Program::At(_, inside) => program_syntax(inside, names, down)?,
    })
}

/// A lambda in a body, `down` levels below; one whose domain is a constant over types is an
/// arrow, as a function is.
fn lambda_syntax<'t>(
    domain: &'t Program,
    body: &'t Program,
    scope: &'t Scope,
    names: &[&'t str],
    down: u32,
) -> Option<Ast<'t>> {
    let inner: Vec<&str> = match scope.0.names.is_empty() {
        true => names.iter().copied().chain(["_"]).collect(),
        false => scope.0.names.iter().map(|name| &**name).collect(),
    };
    let parameter = inner.last().copied().unwrap_or("_");
    let body_syntax = program_syntax(body, &inner, down)?;
    if let Program::Constant(term) = unplaced(domain)
        && takes_types(term, down)
        && let Some(taken) = term_syntax_at(term, down + 1)
    {
        let named = Some(parameter).filter(|name| !name.is_empty());
        return Some(arrow_syntax(named, body.mentions(0), taken, body_syntax));
    }
    let domain_syntax = match unplaced(domain) {
        Program::Constant(term) if *term == anything() => None,
        domain => Some(Box::new(program_syntax(domain, names, down)?)),
    };
    Some(Ast::Lambda {
        parameter,
        domain: domain_syntax,
        body: Box::new(body_syntax),
        span: 0..0,
        arrow: parameter.is_empty(),
        domain_span: None,
    })
}

fn parts_syntax<'t>(parts: &'t [Program], names: &[&'t str], down: u32) -> Option<Vec<Ast<'t>>> {
    parts
        .iter()
        .map(|part| program_syntax(part, names, down))
        .collect()
}

/// `function argument`, an operator where the function is the builtin one applies.
fn application_syntax<'t>(
    function: &'t Program,
    argument: &'t Program,
    names: &[&'t str],
    down: u32,
) -> Option<Ast<'t>> {
    let argument_syntax = program_syntax(argument, names, down)?;
    if let Some(name) = builtin_named(function) {
        if name == NEGATION {
            return Some(Ast::Operator(NEGATION, 0..0, vec![argument_syntax]));
        }
        if name == REPETITION {
            return Some(Ast::Operator(REPETITION, 0..0, vec![argument_syntax]));
        }
    }
    if let Program::Apply(inner, left) = unplaced(function)
        && let Some(name) = builtin_named(inner)
        && let Some((operator, _, _)) = BINARY.iter().find(|(found, _, _)| *found == name)
    {
        let left = program_syntax(left, names, down)?;
        return Some(Ast::Operator(operator, 0..0, vec![left, argument_syntax]));
    }
    let function = program_syntax(function, names, down)?;
    Some(Ast::Apply(
        Box::new(function),
        Box::new(argument_syntax),
        0..0,
    ))
}

/// The name of the builtin or core function `program` is, holding nothing.
fn builtin_named(program: &Program) -> Option<&str> {
    let Program::Constant(term) = unplaced(program) else {
        return None;
    };
    match term.get::<Builtin>() {
        Some((builtin, held)) if held.is_empty() => Some(builtin.primitive.name()),
        _ => term.get::<Many>().map(|_| REPETITION),
    }
}

fn unplaced(program: &Program) -> &Program {
    match program {
        Program::At(_, inside) => unplaced(inside),
        program => program,
    }
}
