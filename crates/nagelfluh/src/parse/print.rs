//! Values as text that reads back where it can: a box starting with a name on the level its
//! content is on prints as `l: e`, a name on level 0 as `#name`, a name or literal on a higher
//! level as `x@n` (not readable), an unknown as `?n`, a function as `(x :: D) => ..` with its
//! body elided, `x => ..` when it takes anything. A builtin prints as its name and the arguments it
//! holds; a computed unknown as its builtin applied to its parts, with the operators of the grammar
//! where it has one (`?0 + 1.0`), and one that occurs more than once as `$1` after the root
//! (`$1, $1 where $1 = ?0 + ?1`). A negative number is parenthesised where `-` would bind
//! otherwise. Knows the kernel's kinds of atom; another prints as the kernel writes it. Over 300
//! lines: one writer per kind of atom, and the sharing of computed unknowns.

use std::collections::BTreeSet;

use crate::kernel::{
    Anything, BaseType, Boxed, Builtin, Closure, Computed, IntType, Literal, Named, Number,
    OpaqueType, Term, Text, Universe, Unknown, alternatives,
};

use super::grammar::{BINARY, NEGATION, UNARY_BINDING};

/// How tightly an application binds, and an operand of one.
const APPLICATION_BINDING: u8 = UNARY_BINDING + 1;
const OPERAND_BINDING: u8 = APPLICATION_BINDING + 1;
/// The binding of an element of a tuple or the content of a label: looser than every operator.
const ELEMENT_BINDING: u8 = 1;

/// Where an atom is written: alone (the whole term), as an element of a tuple or sum, or as
/// the content of a label, where `l: e` and a function need parentheses.
#[derive(Clone, Copy, PartialEq)]
enum Position {
    Alone,
    Element,
    Tight,
}

/// `term` as source text.
pub fn print(term: &Term) -> String {
    let printer = Printer {
        shared: shared_computed(term),
    };
    let mut text = printer.term(term);
    for (position, shared) in printer.shared.iter().enumerate() {
        text.push_str(if position == 0 { " where " } else { ", " });
        let body = printer.computed(shared, ELEMENT_BINDING);
        text.push_str(&format!("${} = {body}", position + 1));
    }
    text
}

/// The computed unknowns that occur more than once in a term, each once, parts first.
fn shared_computed(term: &Term) -> Vec<Term> {
    let mut seen: Vec<(Term, usize)> = Vec::new();
    count(term, &mut seen);
    seen.into_iter()
        .filter(|(_, times)| *times > 1)
        .map(|(t, _)| t)
        .collect()
}

/// Counts the computed unknowns in `term`, walking into the parts of each the first time.
fn count(term: &Term, seen: &mut Vec<(Term, usize)>) {
    for atom in alternatives(term).iter().flatten() {
        if atom.get::<Computed>().is_some()
            && let Some((_, times)) = seen.iter_mut().find(|(t, _)| t == atom)
        {
            *times += 1;
            continue;
        }
        atom.clone().map_children(&mut |child| {
            count(&child, seen);
            child
        });
        if atom.get::<Computed>().is_some() {
            seen.push((atom.clone(), 1));
        }
    }
}

struct Printer {
    shared: Vec<Term>,
}

impl Printer {
    fn term(&self, term: &Term) -> String {
        let words = alternatives(term);
        match words.as_slice() {
            [] => "!".to_owned(),
            [word] if word.len() == 1 => self.atom(&word[0], Position::Alone),
            _ => words
                .iter()
                .map(|w| self.alternative(w))
                .collect::<Vec<_>>()
                .join(" | "),
        }
    }

    fn alternative(&self, atoms: &[Term]) -> String {
        if atoms.is_empty() {
            return "()".to_owned();
        }
        atoms
            .iter()
            .map(|a| self.atom(a, Position::Element))
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn atom(&self, term: &Term, position: Position) -> String {
        if term.get::<Computed>().is_some() {
            return self.operand(term, ELEMENT_BINDING);
        }
        if let Some((builtin, held)) = term.get::<Builtin>() {
            return self.builtin(builtin, held, position);
        }
        if let Some((named, ())) = term.get::<Named>() {
            return match named.level {
                0 => format!("#{}", named.name),
                level => format!("{}@{level}", named.name),
            };
        }
        if let Some((Boxed, inside)) = term.get::<Boxed>() {
            return self.box_text(inside, position);
        }
        if let Some((closure, ())) = term.get::<Closure>() {
            return self.function(closure, position);
        }
        if let Some((unknown, ())) = term.get::<Unknown>() {
            return format!("?{}", unknown.identity);
        }
        let known = term.get::<Literal<Number>>().is_some()
            || term.get::<Literal<Text>>().is_some()
            || term.get::<BaseType<Number>>().is_some()
            || term.get::<IntType>().is_some()
            || term.get::<BaseType<Text>>().is_some()
            || term.get::<OpaqueType>().is_some()
            || term.get::<Universe>().is_some()
            || term.get::<Anything>().is_some();
        match known {
            true => term.to_string(),
            false => format!("({term})"),
        }
    }

    /// `l: e` when the label reads back as it is, else `{..}`.
    fn box_text(&self, inside: &[Term], position: Position) -> String {
        let Some((label, content)) = inside.split_first() else {
            return "{}".to_owned();
        };
        match label.get::<Named>() {
            Some((named, ())) if Self::reads_back(named.level, content) => {
                let text = format!("{}: {}", named.name, self.label_content(content));
                match position {
                    Position::Tight => format!("({text})"),
                    _ => text,
                }
            }
            _ => format!("{{{}}}", self.alternative(inside)),
        }
    }

    /// Whether `l: content` gives the label level `level` back: the level the content is on, or 0
    /// when it has no names.
    fn reads_back(level: u32, content: &[Term]) -> bool {
        let mut levels = BTreeSet::new();
        for atom in content {
            atom.levels(&mut levels);
        }
        levels.len() <= 1 && levels.first().copied().unwrap_or(0) == level
    }

    fn label_content(&self, content: &[Term]) -> String {
        match content {
            [] => "()".to_owned(),
            [single] => self.atom(single, Position::Tight),
            several => format!("({})", self.alternative(several)),
        }
    }

    fn function(&self, closure: &Closure, position: Position) -> String {
        let text = match closure.domain.get::<Anything>() {
            Some(_) => "x => ..".to_owned(),
            None => format!("(x :: {}) => ..", print(&closure.domain)),
        };
        match position {
            Position::Alone => text,
            _ => format!("({text})"),
        }
    }

    /// `name a b`, in parentheses unless alone.
    fn builtin(&self, builtin: &Builtin, held: &[Term], position: Position) -> String {
        let text = self.application(builtin.primitive.name(), held);
        match (position, held.is_empty()) {
            (Position::Alone, _) | (_, true) => text,
            _ => format!("({text})"),
        }
    }

    /// An atom where an expression binding at least `binding` is needed.
    fn operand(&self, atom: &Term, binding: u8) -> String {
        if let Some(position) = self.shared.iter().position(|t| t == atom) {
            return format!("${}", position + 1);
        }
        if atom.get::<Computed>().is_some() {
            return self.computed(atom, binding);
        }
        let text = self.atom(atom, Position::Element);
        match text.starts_with('-') && binding > UNARY_BINDING {
            true => format!("({text})"),
            false => text,
        }
    }

    /// A computed unknown: an operator where the grammar has one, else its builtin applied.
    fn computed(&self, atom: &Term, binding: u8) -> String {
        let Some((computed, arguments)) = atom.get::<Computed>() else {
            return self.operand(atom, binding);
        };
        let name = computed.primitive.name();
        let single: Option<Vec<Term>> = arguments
            .iter()
            .map(|a| match alternatives(a).as_slice() {
                [word] if word.len() == 1 => Some(word[0].clone()),
                _ => None,
            })
            .collect();
        let (text, own) = match (computed.component, single.as_deref()) {
            (Some(k), _) => {
                let applied = self.application(name, arguments);
                (format!("({applied}).{k}"), OPERAND_BINDING)
            }
            (None, Some([left, right]))
                if let Some((_, symbol, b)) = BINARY.iter().find(|o| o.0 == name) =>
            {
                (
                    format!(
                        "{} {symbol} {}",
                        self.operand(left, *b),
                        self.operand(right, b + 1)
                    ),
                    *b,
                )
            }
            (None, Some([inner])) if name == NEGATION => {
                let inner = self.operand(inner, UNARY_BINDING);
                let space = if inner.starts_with('-') { " " } else { "" };
                (format!("-{space}{inner}"), UNARY_BINDING)
            }
            _ => (self.application(name, arguments), APPLICATION_BINDING),
        };
        match own < binding {
            true => format!("({text})"),
            false => text,
        }
    }

    /// `name` applied to `arguments`, each a flat tuple.
    fn application(&self, name: &str, arguments: &[Term]) -> String {
        let mut text = name.to_owned();
        for argument in arguments {
            let atoms = &alternatives(argument)[0];
            let written = match atoms.as_slice() {
                [single] => self.operand(single, OPERAND_BINDING),
                several => {
                    let parts: Vec<String> = several
                        .iter()
                        .map(|a| self.operand(a, ELEMENT_BINDING))
                        .collect();
                    format!("({})", parts.join(", "))
                }
            };
            text.push(' ');
            text.push_str(&written);
        }
        text
    }
}
