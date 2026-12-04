//! Edits as rewrites of a program's text: each changes only what it concerns, an edit and its
//! inverse give the text back, and an edit that would not check is refused.

use nagelfluh::{
    edit::{Edit, EditError, apply},
    environment::Environment,
};

const SOURCE: &str = "// a scene to edit
pos = p;
level  =  smooth 0.2 bass t;   // spacing and comments stay
gain = max 0.5 level;
size = clamp gain 0.1 2.0;
length p - size
";

fn environment() -> Environment {
    Environment::new(&["bass".to_owned()])
}

fn edited(edit: Edit) -> Result<String, EditError> {
    apply(SOURCE, &edit, &environment())
}

/// The lines of `after` that differ from `SOURCE`'s.
fn changed_lines(after: &str) -> Vec<String> {
    let before: Vec<&str> = SOURCE.lines().collect();
    after
        .lines()
        .filter(|line| !before.contains(line))
        .map(str::to_owned)
        .collect()
}

fn name(s: &str) -> String {
    s.to_owned()
}

#[test]
fn a_value_is_set_in_place() {
    let after = edited(Edit::SetValue {
        definition: name("level"),
        argument: 0,
        value: 0.35,
    })
    .unwrap();
    assert_eq!(
        changed_lines(&after),
        ["level  =  smooth 0.35 bass t;   // spacing and comments stay"]
    );
}

#[test]
fn a_literal_becomes_a_knob_and_back() {
    let knob = edited(Edit::ToKnob {
        definition: name("size"),
        argument: 1,
    })
    .unwrap();
    assert_eq!(changed_lines(&knob), ["size = clamp gain knob 0.1 2.0;"]);
    let back = apply(
        &knob,
        &Edit::FromKnob {
            definition: name("size"),
            argument: 1,
        },
        &environment(),
    )
    .unwrap();
    assert_eq!(back, SOURCE);
}

#[test]
fn connecting_puts_the_source_in_and_disconnecting_puts_the_literal_back() {
    let connected = edited(Edit::Connect {
        definition: name("size"),
        argument: 1,
        source: name("level"),
    })
    .unwrap();
    assert_eq!(changed_lines(&connected), ["size = clamp gain level 2.0;"]);
    let previous = Some(name("0.1"));
    let back = apply(
        &connected,
        &Edit::Disconnect {
            definition: name("size"),
            argument: 1,
            previous,
        },
        &environment(),
    );
    assert_eq!(back.unwrap(), SOURCE);
}

#[test]
fn a_source_defined_later_is_refused() {
    let refused = edited(Edit::Connect {
        definition: name("level"),
        argument: 0,
        source: name("gain"),
    });
    assert_eq!(
        refused,
        Err(EditError::DefinedLater {
            from: name("gain"),
            target: name("level")
        })
    );
}

#[test]
fn disconnecting_without_a_previous_value_gives_the_default_as_a_knob() {
    let after = edited(Edit::Disconnect {
        definition: name("level"),
        argument: 0,
        previous: None,
    })
    .unwrap();
    assert_eq!(
        changed_lines(&after),
        ["level  =  smooth knob 0.0 bass t;   // spacing and comments stay"]
    );
}

#[test]
fn a_node_is_added_with_a_fresh_name_and_deleted_again() {
    let added = edited(Edit::Add {
        callee: name("abs"),
    })
    .unwrap();
    assert_eq!(changed_lines(&added), ["abs_1 = abs (knob 0.0);"]);
    let back = apply(
        &added,
        &Edit::Delete {
            definition: name("abs_1"),
        },
        &environment(),
    )
    .unwrap();
    assert_eq!(back, SOURCE);
}

#[test]
fn a_node_that_is_read_is_not_deleted() {
    let refused = edited(Edit::Delete {
        definition: name("level"),
    });
    assert_eq!(
        refused,
        Err(EditError::InUse {
            definition: name("level"),
            readers: name("gain")
        })
    );
}

#[test]
fn a_rename_reaches_every_use_and_back() {
    let renamed = edited(Edit::Rename {
        from: name("level"),
        to: name("loud"),
    })
    .unwrap();
    assert_eq!(renamed.matches("loud").count(), 2);
    assert!(renamed.contains("// spacing and comments stay"));
    let back = apply(
        &renamed,
        &Edit::Rename {
            from: name("loud"),
            to: name("level"),
        },
        &environment(),
    )
    .unwrap();
    assert_eq!(back, SOURCE);
    assert_eq!(
        edited(Edit::Rename {
            from: name("level"),
            to: name("gain")
        }),
        Err(EditError::Taken(name("gain")))
    );
}

#[test]
fn an_edit_that_would_not_check_is_refused() {
    let refused = edited(Edit::Connect {
        definition: name("level"),
        argument: 0,
        source: name("pos"),
    });
    assert!(
        matches!(refused, Err(EditError::Type(ref m)) if m.contains("seconds")),
        "{refused:?}"
    );
}

#[test]
fn awkward_knob_values_are_written_as_literals_that_compile() {
    for value in [-0.5, 1e-7, 1e20, -3.0] {
        let text = nagelfluh::knob::literal(value, false).unwrap();
        let written = format!("r = knob {text}; length p - r");
        nagelfluh::scene::editor_graph(&written, &environment()).unwrap();
        assert_eq!(text.parse::<f32>().unwrap(), value);
    }
    assert_eq!(nagelfluh::knob::literal(f32::NAN, false), None);
    assert_eq!(nagelfluh::knob::literal(f32::INFINITY, false), None);
    assert_eq!(nagelfluh::knob::literal(-3.4, true).as_deref(), Some("-3"));
}

#[test]
fn a_plain_literal_set_negative_is_parenthesised() {
    let source = "r = max 0.5 0.1; length p - r";
    let edited = apply(
        source,
        &Edit::SetValue {
            definition: name("r"),
            argument: 0,
            value: -0.5,
        },
        &environment(),
    );
    assert_eq!(edited.as_deref(), Ok("r = max (-0.5) 0.1; length p - r"));
}
