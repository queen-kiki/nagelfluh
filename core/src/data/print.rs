//! Data as text, for a person. Alternatives are joined by `|`, the places of a tuple by `,`;
//! `#x` is a name, `label: content` and `{content}` are boxes, `T*` is a run. A base type
//! prints by its name, with its level when that is not 1; a leaf with its level when that is
//! not 0.

use std::fmt::{self, Display, Formatter};

use super::{
    atoms::Atoms,
    hedge::{Data, Item, Later, Place},
    leaf::{Kind, Leaf, Level, Token},
    leaf_set::Described,
};
use crate::deep::deep;

impl Display for Data {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        deep(|| {
            let alternatives = self.alternatives();
            if alternatives.is_empty() {
                return f.write_str("!");
            }
            for (at, alternative) in alternatives.iter().enumerate() {
                if at > 0 {
                    f.write_str(" | ")?;
                }
                let grouped = alternatives.len() > 1 && alternative.len() > 1;
                write_alternative(alternative, grouped, f)?;
            }
            Ok(())
        })
    }
}

fn write_alternative(alternative: &[Item], grouped: bool, f: &mut Formatter<'_>) -> fmt::Result {
    if alternative.is_empty() {
        return f.write_str("()");
    }
    if grouped {
        f.write_str("(")?;
    }
    for (at, item) in alternative.iter().enumerate() {
        if at > 0 {
            f.write_str(", ")?;
        }
        write_item(item, alternative.len() > 1, f)?;
    }
    if grouped {
        f.write_str(")")?;
    }
    Ok(())
}

fn write_item(item: &Item, in_tuple: bool, f: &mut Formatter<'_>) -> fmt::Result {
    match item {
        Item::Now(Place::One(atoms)) => write_atoms(atoms, in_tuple, f),
        Item::Now(Place::Many(atoms)) => {
            write_atoms(atoms, true, f)?;
            f.write_str("*")
        }
        Item::Later(Later::Var(variable)) => write!(f, "t{variable}"),
        Item::Later(Later::Mu(variable, description)) => {
            write!(f, "(μ t{variable}. {description})")
        }
        Item::Later(Later::Both(first, second)) => write!(f, "(({first}) & ({second}))"),
        Item::Later(Later::Star(of)) => write!(f, "({of})*"),
    }
}

/// The parts of a set of atoms joined by `|`, in brackets when there are several and `tight`.
fn write_atoms(atoms: &Atoms, tight: bool, f: &mut Formatter<'_>) -> fmt::Result {
    let (leaves, boxes) = atoms.leaves_and_boxes();
    let mut parts: Vec<String> = match leaves.described() {
        Described::Leaves(leaves) => leaves.iter().map(leaf_text).collect(),
        Described::Kinds(kinds, level) => vec![base_type_text(&kinds, level)],
        Described::Every => vec!["Leaf".into()],
        Described::Other => vec!["<leaves>".into()],
    };
    for (label, content) in boxes {
        parts.push(match label {
            Some(Some(label)) => format!("{label}: {}", in_brackets(&content)),
            Some(None) => format!("{{{content}}}"),
            None => format!("{{_: {content}}}"),
        });
    }
    match parts.as_slice() {
        [one] => f.write_str(one),
        _ if tight => write!(f, "({})", parts.join(" | ")),
        _ => f.write_str(&parts.join(" | ")),
    }
}

/// What a labelled box holds, in brackets when it is more than one atom.
fn in_brackets(content: &Data) -> String {
    let one_place = content.alternatives().len() == 1
        && content
            .alternatives()
            .iter()
            .all(|alternative| alternative.len() == 1);
    if one_place {
        content.to_string()
    } else {
        format!("({content})")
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

fn base_type_text(kinds: &[Kind], level: Level) -> String {
    let name = match kinds {
        [Kind::Whole, Kind::Fraction] => "Num",
        [Kind::Whole] => "Int",
        [Kind::Text] => "Text",
        [Kind::Name] => "Name",
        [Kind::Name, Kind::Whole, Kind::Fraction, Kind::Text] => "Leaf",
        _ => "<leaves>",
    };
    if level == 1 {
        name.into()
    } else {
        format!("{name}@{level}")
    }
}
