//! The term formers a person writes anew: every constructor of the syntax tree that makes a
//! value of its own, with its blank form, a hole where a part goes. The name of a former is
//! decided from the syntax tree, so a constructor added to the grammar is decided here too.
//! Knows the grammar, not what an editor does with a former.

use chumsky::Parser;

use super::grammar::{Ast, term_grammar};

/// One former: what it is called and how it is written with nothing in it yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Former {
    pub name: &'static str,
    pub written: &'static str,
}

/// One blank per former, each read by the grammar to find which former it is.
const BLANKS: &[&str] = &[
    "0.0",
    "\"\"",
    "#name",
    "(_, _)",
    "(label: _)",
    "{_}",
    "_ | _",
    "x => _",
    "()",
    "!",
];

/// What the former at the root of `term` is called; `None` for what makes no value of its
/// own: a read of something bound elsewhere, a type, an application, a definition.
fn name_of(term: &Ast) -> Option<&'static str> {
    match term {
        Ast::Number(..) => Some("Number"),
        Ast::Text(..) => Some("Text"),
        Ast::Bare(..) => Some("Name"),
        Ast::Tuple(parts) if parts.is_empty() => Some("Unit"),
        Ast::Tuple(_) => Some("Tuple"),
        Ast::Field(..) => Some("Label"),
        Ast::Boxed(_) => Some("Box"),
        Ast::Sum(parts) if parts.is_empty() => Some("Nothing"),
        Ast::Sum(_) => Some("Sum"),
        Ast::Lambda {
            parameter, domain, ..
        } if !parameter.is_empty() && !matches!(domain.as_deref(), Some(Ast::Lift(_))) => {
            Some("Function")
        }
        Ast::Lambda { .. } => None,
        Ast::Name(..) | Ast::Levelled(..) | Ast::Use(..) | Ast::Given(..) => None,
        Ast::Lift(_) => None,
        Ast::Apply(..) | Ast::Operator(..) | Ast::Project(..) | Ast::Get(..) => None,
        Ast::Define(..) => None,
    }
}

/// The formers, in the order of their blanks.
pub fn formers() -> Vec<Former> {
    let former = |written: &&'static str| {
        let parsed = term_grammar().parse(super::input(written)).into_result();
        let name = name_of(&parsed.ok()?)?;
        Some(Former { name, written })
    };
    BLANKS.iter().filter_map(former).collect()
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    #[test]
    fn every_blank_is_a_former_of_its_own() {
        let formers = formers();
        let names: BTreeSet<&str> = formers.iter().map(|former| former.name).collect();
        assert_eq!(formers.len(), BLANKS.len(), "{formers:?}");
        assert_eq!(names.len(), BLANKS.len(), "{formers:?}");
    }

    #[test]
    fn a_tuple_is_written_with_holes_and_names_no_type() {
        let tuple = formers().into_iter().find(|former| former.name == "Tuple");
        assert_eq!(tuple.map(|former| former.written), Some("(_, _)"));
    }
}
