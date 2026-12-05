//! Printing a kernel value back as surface syntax.

use crate::kernel::{
    Atom, BaseType, Boxed, Builtin, Closure, IntType, Literal, Named, Number, Repeated, Term, Text,
    alternatives, anything,
};

/// Writes `term` in surface syntax where it can be read back.
pub fn print(term: &Term) -> String {
    print_term(term, Position::Alone)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Position {
    Alone,
    InTuple,
    InRecord,
}

fn print_term(term: &Term, position: Position) -> String {
    let words = alternatives(term);
    if words.is_empty() {
        return "!".to_owned();
    }
    if words.len() == 1 {
        return print_word(&words[0], position);
    }
    let parts: Vec<String> = words
        .iter()
        .map(|w| print_word(w, Position::Alone))
        .collect();
    let joined = parts.join(" | ");
    match position {
        Position::Alone => joined,
        Position::InTuple | Position::InRecord => format!("({joined})"),
    }
}

fn print_word(word: &[Term], position: Position) -> String {
    if word.is_empty() {
        return "()".to_owned();
    }
    if word.len() == 1 {
        return print_atom(&word[0], position);
    }
    let parts: Vec<String> = word
        .iter()
        .map(|a| print_atom(a, Position::InTuple))
        .collect();
    let joined = parts.join(", ");
    match position {
        Position::Alone | Position::InRecord => joined,
        Position::InTuple => format!("({joined})"),
    }
}

fn print_atom(atom: &Term, position: Position) -> String {
    if let Some((Boxed, inside)) = atom.get::<Boxed>() {
        if let Some((first, rest)) = inside.split_first()
            && let Some((named, ())) = first.get::<Named>()
            && named.level <= 1
        {
            let value = print_word(rest, Position::InRecord);
            let text = format!("{}: {value}", named.name);
            return match position {
                Position::Alone | Position::InTuple | Position::InRecord => text,
            };
        }
        let inner = print_word(inside, Position::Alone);
        return format!("{{{inner}}}");
    }
    if let Some((closure, ())) = atom.get::<Closure>() {
        let text = match closure.domain == anything() {
            true => "x => ..".to_owned(),
            false => format!("(x :: {}) => ..", print(&closure.domain)),
        };
        return match position {
            Position::Alone => text,
            _ => format!("({text})"),
        };
    }
    if let Some((builtin, held)) = atom.get::<Builtin>() {
        let mut out = builtin.primitive.name().to_owned();
        for arg in held {
            out.push_str(&format!(" ({})", print(arg)));
        }
        return out;
    }
    if let Some((named, ())) = atom.get::<Named>() {
        return match named.level {
            0 => format!("#{}", named.name),
            level => format!("#{}@{level}", named.name),
        };
    }
    if let Some((Repeated, content)) = atom.get::<Repeated>()
        && content.get::<Atom>().is_none()
    {
        return match alternatives(content).as_slice() {
            [word] if word.len() == 1 => format!("{}*", print(content)),
            _ => format!("({})*", print(content)),
        };
    }
    if atom.get::<Literal<Number>>().is_some()
        || atom.get::<Literal<Text>>().is_some()
        || atom.get::<BaseType<Number>>().is_some()
        || atom.get::<BaseType<Text>>().is_some()
        || atom.get::<IntType>().is_some()
        || atom.get::<Repeated>().is_some()
    {
        return format!("{atom}");
    }
    format!("{atom}")
}
