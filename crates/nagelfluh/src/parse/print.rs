//! Printing a kernel value back as surface syntax: the value as a syntax tree, which the
//! formatter writes (`format.rs`). A function prints with its body, the program written back
//! with the names it kept (`Scope`, the names of definitions); what it captured prints as the
//! name it was read by when that name stands for one value in the run, else as the value. The
//! builtins of the operators print as operators. Where a name was not kept, or an atom has no syntax, `..` stands in, and
//! the text no longer reads back.

use std::borrow::Cow;

use crate::kernel::{
    Atom, BaseType, Boxed, Builtin, Closure, Fold, IntType, Literal, Many, Named, Nat, NatTree,
    Number, Program, Repeated, Sum, Term, Text, Tuple, Unbox, Within, anything,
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

/// A normal form: a sum of alternatives, each a tuple or one atom (`alternatives.rs`), read
/// from its own nodes so that the syntax borrows its names.
fn term_syntax(term: &Term) -> Ast<'_> {
    match term.get::<Sum>() {
        Some((Sum, alternatives)) => Ast::Sum(alternatives.iter().map(word_syntax).collect()),
        None => word_syntax(term),
    }
}

/// One alternative: a tuple of atoms, or one atom.
fn word_syntax(word: &Term) -> Ast<'_> {
    match word.get::<Tuple>() {
        Some((Tuple, atoms)) => atoms_syntax(atoms),
        None => atom_syntax(word),
    }
}

fn atoms_syntax(atoms: &[Term]) -> Ast<'_> {
    match atoms {
        [] => Ast::Tuple(Vec::new(), true),
        [atom] => atom_syntax(atom),
        atoms => Ast::Tuple(atoms.iter().map(atom_syntax).collect(), false),
    }
}

fn atom_syntax(atom: &Term) -> Ast<'_> {
    if let Some((Boxed, inside)) = atom.get::<Boxed>() {
        return boxed_syntax(inside);
    }
    if let Some((closure, ())) = atom.get::<Closure>() {
        return closure_syntax(closure);
    }
    if let Some((builtin, held)) = atom.get::<Builtin>() {
        return applied(builtin.primitive.name(), held);
    }
    if let Some((named, ())) = atom.get::<Named>() {
        return Ast::Bare(&named.name, named.level);
    }
    if let Some((literal, ())) = atom.get::<Literal<Number>>() {
        let written = Cow::Owned(literal.value.to_string());
        return Ast::Number(literal.value.0, literal.level, written, 0..0);
    }
    if let Some((literal, ())) = atom.get::<Literal<Text>>() {
        return Ast::Text(literal.value.0.to_string(), literal.level, 0..0);
    }
    if let Some((base, ())) = atom.get::<BaseType<Number>>() {
        return family("Num", Some(base.level), 1);
    }
    if let Some((base, ())) = atom.get::<BaseType<Text>>() {
        return family("Text", Some(base.level), 1);
    }
    if let Some((int, ())) = atom.get::<IntType>() {
        return family("Int", Some(int.level), 1);
    }
    if let Some((tree, ())) = atom.get::<NatTree>() {
        return family("NatTree", Some(tree.level), 1);
    }
    if let Some((found, ())) = atom.get::<Atom>() {
        return family("Atom", found.level, u32::MAX);
    }
    if let Some((Repeated, content)) = atom.get::<Repeated>() {
        return match content.get::<Atom>() {
            Some((found, ())) if found.level.is_none() => Ast::Name("Any", 0..0),
            _ => Ast::Operator(REPETITION, 0..0, vec![term_syntax(content)]),
        };
    }
    if let Some((Fold, held)) = atom.get::<Fold>() {
        return applied("fold", held);
    }
    if let Some((Within, held)) = atom.get::<Within>() {
        return applied("within", held);
    }
    for (found, name) in [
        (atom.get::<Nat>().is_some(), "nat"),
        (atom.get::<Unbox>().is_some(), "unbox"),
        (atom.get::<Many>().is_some(), "many"),
    ] {
        if found {
            return Ast::Name(name, 0..0);
        }
    }
    Ast::Name(ELIDED, 0..0)
}

/// `name`, or `name@level` when the level is not `plain`; `name` alone with no level.
fn family(name: &'static str, level: Option<u32>, plain: u32) -> Ast<'static> {
    match level {
        Some(level) if level != plain => Ast::Levelled(name, level, 0..0),
        _ => Ast::Name(name, 0..0),
    }
}

/// `{a, b}`, or `l: a, b` for a box that starts with a label on level 0 or 1.
fn boxed_syntax(inside: &[Term]) -> Ast<'_> {
    if let Some((first, rest)) = inside.split_first()
        && let Some((named, ())) = first.get::<Named>()
        && named.level <= 1
    {
        return Ast::Field(&named.name, Box::new(atoms_syntax(rest)), 0..0, false);
    }
    Ast::Boxed(Box::new(atoms_syntax(inside)))
}

/// The function `name` holding the arguments `held`.
fn applied<'t>(name: &'t str, held: &'t [Term]) -> Ast<'t> {
    held.iter()
        .fold(Ast::Name(name, 0..0), |function, argument| {
            Ast::Apply(Box::new(function), Box::new(term_syntax(argument)), 0..0)
        })
}

fn closure_syntax(closure: &Closure) -> Ast<'_> {
    let names: Vec<&str> = closure.scope.0.names.iter().map(|name| &**name).collect();
    let parameter = names.last().copied();
    let domain = (closure.domain != anything())
        .then(|| Box::new(parenthesized(term_syntax(&closure.domain))));
    let body = match parameter {
        Some(_) => program_syntax(&closure.body, &names),
        None => Ast::Name(ELIDED, 0..0),
    };
    Ast::Lambda {
        // An arrow's closure has no parameter name: its domain is the lift of what the arrow
        // wrote, which a lambda reads back as it is.
        parameter: parameter.filter(|p| !p.is_empty()).unwrap_or("_"),
        domain,
        body: Box::new(body),
        span: 0..0,
        arrow: false,
        domain_span: None,
    }
}

/// `program` as syntax, its variables named from `names`, innermost last.
fn program_syntax<'t>(program: &'t Program, names: &[&'t str]) -> Ast<'t> {
    let syntax = |inside: &'t Program| Box::new(program_syntax(inside, names));
    match program {
        Program::Variable(index) => {
            let name = names.len().checked_sub(1 + index).map(|at| names[at]);
            Ast::Name(name.unwrap_or(ELIDED), 0..0)
        }
        Program::Constant(term) => term_syntax(term),
        Program::Captured { value, name } => match &name.0 {
            Some(name) => Ast::Name(name, 0..0),
            None => term_syntax(value),
        },
        Program::Tuple(parts) => Ast::Tuple(parts_syntax(parts, names), true),
        Program::Sum(parts) => Ast::Sum(parts_syntax(parts, names)),
        Program::Boxed(inside) => Ast::Boxed(syntax(inside)),
        Program::Lift(inside) => Ast::Lift(syntax(inside)),
        Program::Project(inside, position) => Ast::Project(syntax(inside), *position, 0..0),
        Program::Get(inside, label) => Ast::Get(syntax(inside), label, None, 0..0),
        Program::GetAt(inside, label, level) => Ast::Get(syntax(inside), label, Some(*level), 0..0),
        Program::Field { name, content, .. } => Ast::Field(name, syntax(content), 0..0, false),
        Program::Apply(function, argument) => application_syntax(function, argument, names),
        Program::Define { value, body, name } => {
            let statement = Statement {
                name: &name.0,
                span: 0..0,
                value: program_syntax(value, names),
                value_span: 0..0,
                whole: 0..0,
                qualifier: Qualifier::Public,
            };
            let inner: Vec<&str> = names.iter().copied().chain([&*name.0]).collect();
            Ast::Define(Box::new(statement), Box::new(program_syntax(body, &inner)))
        }
        Program::Lambda {
            domain,
            body,
            scope,
        } => {
            let domain_syntax = match &**domain {
                Program::Constant(term) if *term == anything() => None,
                domain => Some(syntax(domain)),
            };
            let inner: Vec<&str> = match scope.0.names.is_empty() {
                true => names.iter().copied().chain(["_"]).collect(),
                false => scope.0.names.iter().map(|name| &**name).collect(),
            };
            let parameter = inner.last().copied().unwrap_or("_");
            Ast::Lambda {
                parameter,
                domain: domain_syntax,
                body: Box::new(program_syntax(body, &inner)),
                span: 0..0,
                arrow: parameter.is_empty(),
                domain_span: None,
            }
        }
        Program::At(_, inside) => program_syntax(inside, names),
    }
}

fn parts_syntax<'t>(parts: &'t [Program], names: &[&'t str]) -> Vec<Ast<'t>> {
    parts
        .iter()
        .map(|part| program_syntax(part, names))
        .collect()
}

/// `function argument`, an operator where the function is the builtin one applies.
fn application_syntax<'t>(
    function: &'t Program,
    argument: &'t Program,
    names: &[&'t str],
) -> Ast<'t> {
    let argument_syntax = program_syntax(argument, names);
    if let Some(name) = builtin_named(function) {
        if name == NEGATION {
            return Ast::Operator(NEGATION, 0..0, vec![argument_syntax]);
        }
        if name == REPETITION {
            return Ast::Operator(REPETITION, 0..0, vec![argument_syntax]);
        }
    }
    if let Program::Apply(inner, left) = unplaced(function)
        && let Some(name) = builtin_named(inner)
        && let Some((operator, _, _)) = BINARY.iter().find(|(found, _, _)| *found == name)
    {
        let left = program_syntax(left, names);
        return Ast::Operator(operator, 0..0, vec![left, argument_syntax]);
    }
    let function = program_syntax(function, names);
    Ast::Apply(Box::new(function), Box::new(argument_syntax), 0..0)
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
