//! What an addition would write, without writing it: the value with its holes, the modules it
//! needs used, and its holes named as the editor names them. An editor draws it before it is
//! part of the program and writes it whole where it is connected. Knows the edits and the
//! editor's graph, not how a canvas draws.

use crate::{
    edit::{Edit, EditError, apply},
    editor::{Hole, editor_graph},
    host::Host,
    parse::outline,
};

/// A value written blank.
#[derive(Clone, Debug, PartialEq)]
pub struct Blank {
    /// The value as written, a hole where a part goes: `sdf.sphere _ _`.
    pub value: String,
    /// The modules its names need used.
    pub uses: Vec<String>,
    /// Its holes in the order written.
    pub holes: Vec<Hole>,
    /// An operator as written (`+`, `*`, `-`); none for a name applied or other form.
    pub symbol: Option<String>,
}

/// What `edit`, which adds one definition, would write in `source`.
pub fn blank(source: &str, edit: &Edit, host: &Host) -> Result<Blank, EditError> {
    let after = apply(source, edit, host)?;
    let before = outline(source);
    let outline = outline(&after);
    let known = |name: &str| before.definitions.iter().any(|d| d.name == name);
    let added = outline.definitions.iter().find(|d| !known(&d.name));
    let added = added.ok_or(EditError::AddsNoDefinition)?;
    let used = |name: &str| before.uses.iter().any(|u| u.name == name);
    let uses = outline.uses.iter().filter(|u| !used(&u.name));
    let holes = editor_graph(&after, host)
        .ok()
        .and_then(|graph| graph.nodes.into_iter().find(|n| n.key == added.name))
        .map(|node| node.holes)
        .unwrap_or_default();
    let symbol = added.value.call.as_ref().and_then(|c| c.symbol.clone());
    Ok(Blank {
        value: after[added.value.span.clone()].to_owned(),
        uses: uses.map(|u| u.name.clone()).collect(),
        holes,
        symbol,
    })
}
