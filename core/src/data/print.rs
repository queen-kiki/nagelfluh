//! Data as text, for a person. Alternatives are joined by `|`, the places of a tuple by `,`;
//! `#x` is a name, `label: content` and `{content}` are boxes, `T*` is a run, `μ T. d` a
//! recursive type. A base type prints by its name, with its level when that is not 1; a leaf
//! with its level when that is not 0; `Any`, `Atom` and `Atom@n` by their names. Given
//! `Names`, a piece that is the same as a named one is written by its name, and the leaves of a
//! set by the named sets that cover them, the largest first, then the rest; a name only where
//! it is shorter than what it stands for. Over 300 lines: the
//! writer, one method per part of data, and the names it writes by.

use std::fmt::{self, Display, Formatter};

use super::{
    atoms::Atoms,
    hedge::{Data, Item, Later, Name, Place, Variable},
    leaf::{Kind, Leaf, Level, Token},
    leaf_set::{Described, LeafSet},
};
use crate::deep::deep;

impl Display for Data {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(&self.written_with(&Names::default()))
    }
}

impl Data {
    /// The data as text, its pieces that have a name in `names` written by it.
    pub fn written_with(&self, names: &Names) -> String {
        Writer {
            met: Vec::new(),
            names,
        }
        .data(self)
    }
}

/// Pieces of data with names, for a printer to write in their place. A name for nothing is
/// not kept.
#[derive(Clone, Debug, Default)]
pub struct Names {
    named: Vec<(String, Data)>,
}

impl Names {
    pub fn new(named: impl IntoIterator<Item = (String, Data)>) -> Names {
        let worth = |(_, data): &(String, Data)| !data.is_nothing();
        let mut named: Vec<(String, Data)> = named.into_iter().filter(worth).collect();
        named.sort_by_key(|(name, _)| name.len());
        Names { named }
    }

    pub fn is_empty(&self) -> bool {
        self.named.is_empty()
    }

    /// These names but those of pieces the same as `data`: what writes the parts of `data`,
    /// not `data` itself, by name.
    pub fn except(&self, data: &Data) -> Names {
        let other = |(_, named): &&(String, Data)| !named.same(data).unwrap_or(false);
        let named = self.named.iter().filter(other).cloned().collect();
        Names { named }
    }

    /// These names but `label` and those ending in `.label`.
    pub fn except_names(&self, label: &str) -> Names {
        let qualified = format!(".{label}");
        let other = |(name, _): &&(String, Data)| name != label && !name.ends_with(&qualified);
        let named = self.named.iter().filter(other).cloned().collect();
        Names { named }
    }

    /// The shortest name of a piece that is the same as `data`.
    fn of(&self, data: &Data) -> Option<&str> {
        let same = |(_, named): &&(String, Data)| named.same(data).unwrap_or(false);
        self.named.iter().find(same).map(|(name, _)| name.as_str())
    }

    /// The named pieces that are a set of leaves, largest first: what covers leaves.
    fn leaf_sets(&self) -> Vec<(&str, LeafSet)> {
        let mut sets: Vec<(&str, LeafSet)> = self
            .named
            .iter()
            .filter_map(|(name, data)| Some((name.as_str(), only_leaves(data)?)))
            .collect();
        let size = |set: &LeafSet| set.finite().map_or(usize::MAX, |leaves| leaves.len());
        sets.sort_by_key(|(_, set)| std::cmp::Reverse(size(set)));
        sets
    }
}

/// `data` written out, without names.
fn plain(data: &Data) -> String {
    data.written_with(&Names::default())
}

/// The leaves of `data` when it is one place of leaves and nothing else.
fn only_leaves(data: &Data) -> Option<LeafSet> {
    match data.alternatives().iter().collect::<Vec<_>>().as_slice() {
        [alternative] => match alternative.as_slice() {
            [Item::Now(Place::One(atoms))] => {
                let (leaves, boxes) = atoms.leaves_and_boxes();
                boxes.is_empty().then_some(leaves)
            }
            _ => None,
        },
        _ => None,
    }
}

/// Writes data. A recursive type is named in the order it is met, `T`, `T1`, `T2`, so that
/// one piece of data is written the same every time.
struct Writer<'n> {
    met: Vec<Variable>,
    names: &'n Names,
}

impl Writer<'_> {
    fn data(&mut self, data: &Data) -> String {
        if let Some(name) = self.shorter_name(data) {
            return name;
        }
        match data.known_as() {
            Name::Anything => return "Any".to_owned(),
            Name::Atom => return "Atom".to_owned(),
            Name::AtomOn(level) => return format!("Atom@{level}"),
            Name::Univ(level) => return format!("Univ {level}"),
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
        if let Some(name) = self.shorter_name(&Data::atoms(atoms.clone())) {
            return name;
        }
        let (leaves, boxes) = atoms.leaves_and_boxes();
        let (mut parts, leaves) = self.covered(leaves);
        parts.extend(match leaves.described() {
            Described::Leaves(leaves) => leaves.iter().map(leaf_text).collect(),
            Described::Kinds(kinds, level) => base_types(&kinds, level),
            Described::Between {
                after,
                before,
                level,
            } => vec![between_text(after, before, level)],
            Described::Every => vec!["Leaf".into()],
            Described::Mixed { kinds, leaves } => {
                let kinds = kinds
                    .iter()
                    .flat_map(|(kinds, level)| base_types(kinds, *level));
                kinds.chain(leaves.iter().map(leaf_text)).collect()
            }
            Described::Other => vec!["<leaves>".into()],
        });
        for (label, content) in boxes {
            parts.push(match label {
                Some(Some(label)) => {
                    let content =
                        self.not_named(&label.to_string(), |writer| writer.in_brackets(&content));
                    format!("{label}: {content}")
                }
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

    /// The names of named sets of leaves that cover part of `leaves`, the largest first, and
    /// the leaves left.
    fn covered(&self, leaves: LeafSet) -> (Vec<String>, LeafSet) {
        let mut names = Vec::new();
        let mut left = leaves;
        for (name, set) in self.names.leaf_sets() {
            let shorter = name.len() < plain(&Data::atoms(Atoms::leaves(set.clone()))).len();
            if shorter && !set.is_nothing() && set.within(&left) {
                left = left.meet(&set.complement());
                names.push(name.to_owned());
            }
        }
        (names, left)
    }

    /// What `write` writes without the names that are `label` or end in `.label`: a field is
    /// not written by its own name.
    fn not_named(&mut self, label: &str, write: impl FnOnce(&mut Writer) -> String) -> String {
        let names = self.names.except_names(label);
        let mut writer = Writer {
            met: std::mem::take(&mut self.met),
            names: &names,
        };
        let written = write(&mut writer);
        self.met = writer.met;
        written
    }

    /// The name of a piece the same as `data`, when it is shorter than `data` written out.
    fn shorter_name(&self, data: &Data) -> Option<String> {
        let name = self.names.of(data)?;
        (name.len() < plain(data).len()).then(|| name.to_owned())
    }

    /// What a labelled box holds, in brackets unless it is `()`, a type known by a name, one
    /// leaf, one base type, one box without a label or the name of a recursive type: a label
    /// inside a label needs them.
    fn in_brackets(&mut self, content: &Data) -> String {
        let named = matches!(
            content.known_as(),
            Name::Anything | Name::Atom | Name::AtomOn(_) | Name::Univ(_)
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
