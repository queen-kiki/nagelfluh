//! Data as text, for a person. Alternatives are joined by `|`, the places of a tuple by `,`;
//! `#x` is a name, `label: content` and `{content}` are boxes, `T*` is a run, `μ T. d` a
//! recursive type. A base type prints by its name, with its level when that is not 1; a leaf
//! with its level when that is not 0; `Any`, `Atom` and `Atom@n` by their names.

use std::fmt::{self, Display, Formatter};

use super::{
    atoms::Atoms,
    hedge::{Data, Item, Later, Name, Place, Variable},
    leaf::{Kind, Leaf, Level, Token},
    leaf_set::Described,
};
use crate::deep::deep;

impl Display for Data {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(&Writer::default().data(self))
    }
}

/// Writes data. A recursive type is named in the order it is met, `T`, `T1`, `T2`, so that
/// one piece of data is written the same every time.
#[derive(Default)]
struct Writer {
    met: Vec<Variable>,
}

impl Writer {
    fn data(&mut self, data: &Data) -> String {
        match data.known_as() {
            Name::Anything => return "Any".to_owned(),
            Name::Atom => return "Atom".to_owned(),
            Name::AtomOn(level) => return format!("Atom@{level}"),
            Name::Recursive(variable, description) => {
                let name = self.name(*variable);
                return deep(|| format!("μ {name}. {}", self.data(description)));
            }
            Name::None => {}
        }
        deep(|| {
            let alternatives = data.alternatives();
            if alternatives.is_empty() {
                return "!".to_owned();
            }
            let grouped = |alternative: &Vec<Item>| alternatives.len() > 1 && alternative.len() > 1;
            let written: Vec<String> = alternatives
                .iter()
                .map(|alternative| self.alternative(alternative, grouped(alternative)))
                .collect();
            written.join(" | ")
        })
    }

    fn alternative(&mut self, alternative: &[Item], grouped: bool) -> String {
        if alternative.is_empty() {
            return "()".to_owned();
        }
        let in_tuple = alternative.len() > 1;
        let items: Vec<String> = alternative
            .iter()
            .map(|item| self.item(item, in_tuple))
            .collect();
        match grouped {
            true => format!("({})", items.join(", ")),
            false => items.join(", "),
        }
    }

    fn item(&mut self, item: &Item, in_tuple: bool) -> String {
        match item {
            Item::Now(Place::One(atoms)) => self.atoms(atoms, in_tuple),
            Item::Now(Place::Many(atoms)) => format!("{}*", self.atoms(atoms, true)),
            Item::Later(Later::Var(variable)) => self.name(*variable),
            Item::Later(Later::Mu(variable, description)) => {
                let name = self.name(*variable);
                format!("(μ {name}. {})", self.data(description))
            }
            Item::Later(Later::Both(first, second)) => {
                format!("(({}) & ({}))", self.data(first), self.data(second))
            }
            Item::Later(Later::Star(of)) => format!("({})*", self.data(of)),
        }
    }

    /// The name of a recursive type: `T` for the first met, then `T1`, `T2`.
    fn name(&mut self, variable: Variable) -> String {
        let met = self.met.iter().position(|known| *known == variable);
        let index = met.unwrap_or_else(|| {
            self.met.push(variable);
            self.met.len() - 1
        });
        match index {
            0 => "T".to_owned(),
            index => format!("T{index}"),
        }
    }

    /// The parts of a set of atoms joined by `|`, in brackets when there are several and
    /// `tight`.
    fn atoms(&mut self, atoms: &Atoms, tight: bool) -> String {
        let (leaves, boxes) = atoms.leaves_and_boxes();
        let mut parts: Vec<String> = match leaves.described() {
            Described::Leaves(leaves) => leaves.iter().map(leaf_text).collect(),
            Described::Kinds(kinds, level) => base_types(&kinds, level),
            Described::Between {
                after,
                before,
                level,
            } => vec![between_text(after, before, level)],
            Described::Every => vec!["Leaf".into()],
            Described::Other => vec!["<leaves>".into()],
        };
        for (label, content) in boxes {
            parts.push(match label {
                Some(Some(label)) => format!("{label}: {}", self.in_brackets(&content)),
                Some(None) => format!("{{{}}}", self.data(&content)),
                None => format!("{{_: {}}}", self.data(&content)),
            });
        }
        match parts.as_slice() {
            [one] => one.clone(),
            _ if tight => format!("({})", parts.join(" | ")),
            _ => parts.join(" | "),
        }
    }

    /// What a labelled box holds, in brackets unless it is `()`, a type known by a name, one
    /// leaf, one base type, one box without a label or the name of a recursive type: a label
    /// inside a label needs them.
    fn in_brackets(&mut self, content: &Data) -> String {
        let named = matches!(
            content.known_as(),
            Name::Anything | Name::Atom | Name::AtomOn(_)
        );
        let unit = content.alternatives().iter().all(Vec::is_empty) && !content.is_nothing();
        let one_part = match content.alternatives().first().map(Vec::as_slice) {
            Some([Item::Now(Place::One(atoms))]) if content.alternatives().len() == 1 => {
                let (leaves, boxes) = atoms.leaves_and_boxes();
                match (leaves.described(), boxes.as_slice()) {
                    (Described::Leaves(leaves), []) => leaves.len() == 1,
                    (Described::Kinds(kinds, level), []) => base_types(&kinds, level).len() == 1,
                    (Described::Every, []) => true,
                    (_, [(Some(None), _)]) => leaves.is_nothing(),
                    _ => false,
                }
            }
            Some([Item::Later(Later::Var(_))]) => content.alternatives().len() == 1,
            _ => false,
        };
        let written = self.data(content);
        match named || unit || one_part {
            true => written,
            false => format!("({written})"),
        }
    }
}

fn leaf_text(leaf: &Leaf) -> String {
    let token = match &leaf.token {
        Token::Name(name) => format!("#{name}"),
        Token::Number(bits) => f64::from_bits(*bits).to_string(),
        Token::Text(text) => format!("{text:?}"),
    };
    if leaf.level == 0 {
        token
    } else {
        format!("{token}@{}", leaf.level)
    }
}

/// The numbers after a number, before a number, or both: `above 3`, `above 3 & below 5`.
fn between_text(after: Option<f64>, before: Option<f64>, level: Level) -> String {
    let bound = |word: &str, bound: f64| {
        // `-0` is `0`.
        let leaf = Leaf::new(Token::number(bound + 0.0), level);
        format!("{word} {}", leaf_text(&leaf))
    };
    let after = after.map(|after| bound("above", after));
    let before = before.map(|before| bound("below", before));
    let both: Vec<String> = after.into_iter().chain(before).collect();
    both.join(" & ")
}

/// The base types that hold the leaves of `kinds` on `level`, by name: `Num` for every number,
/// `Int` for the whole ones; with the level when it is not 1.
fn base_types(kinds: &[Kind], level: Level) -> Vec<String> {
    let has = |kind: Kind| kinds.contains(&kind);
    let numbers = match (has(Kind::Whole), has(Kind::Fraction)) {
        (true, true) => Some("Num"),
        (true, false) => Some("Int"),
        (false, true) => Some("<fractions>"),
        (false, false) => None,
    };
    let names = match kinds.len() == Kind::ALL.len() {
        true => vec!["Leaf"],
        false => numbers
            .into_iter()
            .chain(has(Kind::Text).then_some("Text"))
            .chain(has(Kind::Name).then_some("Name"))
            .collect(),
    };
    let on_level = |name: &str| match level {
        1 => name.to_owned(),
        level => format!("{name}@{level}"),
    };
    names.into_iter().map(on_level).collect()
}
