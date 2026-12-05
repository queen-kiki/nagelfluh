//! How a module says its types look on a canvas: the record a module may provide under
//! `canvas_style`, read for an editor. Per type the module provides, a record of `colour`, the
//! name of a colour of the editor's palette, and `preview`, how a value of the type is shown
//! in a node; both optional, both a bare name (`colour: #cyan`). Knows the host and the
//! kernel's names, not a palette and no particular module.

use crate::{
    host::Host,
    kernel::{Named, Term, alternatives, get, same},
};

/// How a value is shown in a node, beyond its text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Preview {
    /// The value over the whole track, as a curve.
    Curve,
}

const PREVIEWS: &[(&str, Preview)] = &[("curve", Preview::Curve)];

/// What a module says of one type.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Style {
    pub colour: Option<String>,
    pub preview: Option<Preview>,
}

/// The styles of the types the modules of a host provide.
pub struct Styles(Vec<(Term, Style)>);

impl Styles {
    /// The styles stated by the modules `used` and those they use.
    pub fn of(host: &Host, used: &[String]) -> Styles {
        let style = |(ty, declared): (Term, Term)| (ty, style_of(&declared));
        Styles(host.canvas_styles(used).into_iter().map(style).collect())
    }

    /// The style of the type `ty`, when a module states one.
    pub fn style(&self, ty: &Term) -> Option<&Style> {
        let found = self.0.iter().find(|(styled, _)| same(styled, ty));
        found.map(|(_, style)| style)
    }
}

fn style_of(declared: &Term) -> Style {
    let name = |label: &str| get(declared, label).ok().and_then(|term| name_of(&term));
    let preview = name("preview");
    let preview = preview.and_then(|name| PREVIEWS.iter().find(|(n, _)| *n == name));
    Style {
        colour: name("colour"),
        preview: preview.map(|(_, preview)| *preview),
    }
}

/// The name a value is, when it is one bare name.
fn name_of(term: &Term) -> Option<String> {
    let words = alternatives(term);
    let [word] = words.as_slice() else {
        return None;
    };
    let [atom] = word.as_slice() else {
        return None;
    };
    atom.get::<Named>()
        .map(|(named, ())| named.name.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    const MODULE: &str = "Wave = (Num, Num);
Plain = Num;
canvas_style = (Wave: (colour: #green, preview: #curve));
provide (Wave: Wave, Plain: Plain, canvas_style: canvas_style)";

    #[test]
    fn a_type_named_in_canvas_style_has_its_style_and_another_none() {
        let host = Host::new().with_source("waves", MODULE);
        let styles = Styles::of(&host, &["waves".to_owned()]);
        let value = host.module("waves").unwrap();
        let wave = styles.style(&get(&value, "Wave").unwrap()).unwrap();
        assert_eq!(wave.colour.as_deref(), Some("green"));
        assert_eq!(wave.preview, Some(Preview::Curve));
        assert!(styles.style(&get(&value, "Plain").unwrap()).is_none());
    }

    #[test]
    fn a_module_without_canvas_style_says_nothing() {
        let host = Host::new().with_source("plain", "provide (half: 0.5)");
        assert!(Styles::of(&host, &["plain".to_owned()]).0.is_empty());
    }
}
