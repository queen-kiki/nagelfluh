//! The types of what the analysis of a track gives, as a module: `Sound`, `Spectra`, `Events`
//! and `Curve n`. Base types only. A stand-in for the module `viz-data` will offer: it depends on
//! the glue crate alone and moves there unchanged.

use nagelfluh_module::{ColourRole, Declaration, Kind, Module, TypeFormer};

pub const NAME: &str = "track";

pub fn module() -> Module {
    let former = |name: &str, widths| Declaration {
        name: name.into(),
        kind: Kind::TypeFormer(TypeFormer { widths }),
        tooltip: None,
        colour: ColourRole::Track,
    };
    Module {
        name: NAME.into(),
        requires: vec![],
        declarations: vec![
            former("Sound", 0),
            former("Spectra", 0),
            former("Events", 0),
            former("Curve", 1),
        ],
    }
}
