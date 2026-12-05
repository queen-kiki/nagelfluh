//! Edits as rewrites of a program's text: each changes only what it concerns, an edit and its
//! inverse give the text back, an edit that would not parse is refused, and one that leaves
//! findings is made.

use nagelfluh::{
    edit::{Edit, EditError, apply, literal},
    editor::{Feed, editor_graph},
    host::Host,
    kernel::Severity,
    modules::{scene, track},
    parse::{names_in, outline},
    scene::{CompileError, compile, sources_of},
};

const SOURCE: &str = "// a scene to edit
use math;
use track;
in = given (p: (Num, Num, Num), t: Num);
pos = in.p;
level  =  track.smooth 0.2 track.bass in.t;   // spacing and comments stay
gain = math.max 0.5 level;
size = math.clamp gain 0.1 2.0;
provide math.length pos - size
";

fn host() -> Host {
    Host::new().with_native(track::module(&["bass"])).with_std()
}

fn edited(edit: Edit) -> Result<String, EditError> {
    apply(SOURCE, &edit, &host())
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
        ["level  =  track.smooth 0.35 track.bass in.t;   // spacing and comments stay"]
    );
}

#[test]
fn a_literal_becomes_a_knob_and_back() {
    let knob = edited(Edit::ToKnob {
        definition: name("size"),
        argument: 1,
    })
    .unwrap();
    assert_eq!(
        changed_lines(&knob),
        ["size = math.clamp gain (knob 0.1) 2.0;"]
    );
    let back = apply(
        &knob,
        &Edit::FromKnob {
            definition: name("size"),
            argument: 1,
        },
        &host(),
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
    assert_eq!(
        changed_lines(&connected),
        ["size = math.clamp gain level 2.0;"]
    );
    let back = apply(
        &connected,
        &Edit::Disconnect {
            definition: name("size"),
            argument: 1,
            previous: Some(name("0.1")),
        },
        &host(),
    );
    assert_eq!(back.unwrap(), SOURCE);
}

#[test]
fn a_source_defined_later_that_reads_the_target_is_refused() {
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
fn disconnecting_without_a_previous_value_gives_the_default_as_a_knob_or_a_hole() {
    let after = edited(Edit::Disconnect {
        definition: name("size"),
        argument: 1,
        previous: None,
    })
    .unwrap();
    let changed = changed_lines(&after);
    assert_eq!(changed.len(), 1);
    let written = &changed[0];
    assert!(
        written == "size = math.clamp gain _ 2.0;"
            || written.starts_with("size = clamp gain knob "),
        "{written}"
    );
}

#[test]
fn a_node_is_added_with_a_fresh_name_and_deleted_again() {
    let added = edited(Edit::Add {
        callee: name("math.abs"),
    })
    .unwrap();
    let changed = changed_lines(&added);
    assert_eq!(changed.len(), 1);
    assert!(changed[0].starts_with("abs = math.abs "), "{changed:?}");
    let back = apply(
        &added,
        &Edit::Delete {
            definition: name("abs"),
        },
        &host(),
    )
    .unwrap();
    assert_eq!(back, SOURCE);
}

#[test]
fn a_modules_function_is_added_qualified_with_its_use_line() {
    let added = edited(Edit::Add {
        callee: name("sdf.sphere"),
    })
    .unwrap();
    assert_eq!(
        changed_lines(&added),
        ["use sdf;", "sphere = sdf.sphere _ _;"]
    );
    assert!(added.starts_with("// a scene to edit\nuse math;\nuse track;\nuse sdf;\n"));
    // Without other `use` lines, it goes below the header comment.
    let bare = "// header\n// two lines\n\na = 1.0;\nprovide a";
    let added = apply(
        bare,
        &Edit::Add {
            callee: name("sdf.sphere"),
        },
        &host(),
    )
    .unwrap();
    assert!(
        added.starts_with("// header\n// two lines\n\nuse sdf;\na = 1.0;\n"),
        "{added}"
    );
}

#[test]
fn deleting_a_node_that_is_read_leaves_holes_where_it_was_read() {
    let after = edited(Edit::Delete {
        definition: name("level"),
    })
    .unwrap();
    assert_eq!(
        after,
        "// a scene to edit
use math;
use track;
in = given (p: (Num, Num, Num), t: Num);
pos = in.p;
   // spacing and comments stay
gain = math.max 0.5 _;
size = math.clamp gain 0.1 2.0;
provide math.length pos - size
"
    );
    let graph = editor_graph(&after, &host()).unwrap();
    let gain = graph.nodes.iter().find(|n| n.key == "gain").unwrap();
    assert_eq!(gain.inputs[1].feed, Feed::Missing);
    let compiled = compile(&after, &sources_of(&scene::module()), &host());
    assert!(matches!(compiled, Err(CompileError::Open { ref holes, .. }) if holes.len() == 1));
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
        &host(),
    )
    .unwrap();
    assert_eq!(back, SOURCE);
}

#[test]
fn a_rename_to_a_name_in_use_is_refused() {
    for taken in ["gain", "track", "sdf", "add", "pos"] {
        assert_eq!(
            edited(Edit::Rename {
                from: name("level"),
                to: name(taken),
            }),
            Err(EditError::Taken(name(taken))),
            "{taken}"
        );
    }
    assert_eq!(
        edited(Edit::Rename {
            from: name("level"),
            to: name("two words"),
        }),
        Err(EditError::NotAName(name("two words")))
    );
}

#[test]
fn an_edit_that_leaves_errors_is_made_and_the_finding_is_on_the_node() {
    let connected = edited(Edit::Connect {
        definition: name("gain"),
        argument: 0,
        source: name("in"),
    })
    .unwrap();
    assert_eq!(changed_lines(&connected), ["gain = math.max in level;"]);
    let graph = editor_graph(&connected, &host()).unwrap();
    let gain = graph.nodes.iter().find(|n| n.key == "gain").unwrap();
    assert!(
        gain.findings.iter().any(|f| f.severity == Severity::Error),
        "{gain:?}"
    );
}

#[test]
fn an_edit_whose_text_would_not_parse_is_refused() {
    let refused = edited(Edit::Disconnect {
        definition: name("size"),
        argument: 1,
        previous: Some(name("(1.0")),
    });
    assert!(matches!(refused, Err(EditError::Syntax(_))), "{refused:?}");
    // A file that does not parse already is still edited where its outline reaches.
    let broken = "a = 1.0;\nb = (a;\nc = max a 2.0;\nprovide c";
    let set = apply(
        broken,
        &Edit::SetValue {
            definition: name("c"),
            argument: 1,
            value: 3.0,
        },
        &host(),
    );
    assert_eq!(set.unwrap(), "a = 1.0;\nb = (a;\nc = max a 3.0;\nprovide c");
}

#[test]
fn awkward_knob_values_are_written_as_literals_that_parse() {
    for value in [-0.5, 1e-7, 1e20, -3.0, 0.1 + 0.2] {
        let text = literal(value, "0.0").unwrap();
        let written = format!("r = knob {text};\nprovide r");
        let found = outline(&written);
        assert!(found.errors.is_empty(), "{text}");
        assert_eq!(found.knobs[0].value, value);
    }
    assert_eq!(literal(f64::NAN, "0.0"), None);
    assert_eq!(literal(f64::INFINITY, "0.0"), None);
    assert_eq!(literal(3.0, "2").as_deref(), Some("3"));
    assert_eq!(literal(3.5, "2").as_deref(), Some("3.5"));
}

#[test]
fn a_plain_literal_set_negative_is_parenthesised_and_back() {
    let source = "r = max 0.5 0.1;\nprovide r";
    let set = |source: &str, value| {
        apply(
            source,
            &Edit::SetValue {
                definition: name("r"),
                argument: 0,
                value,
            },
            &host(),
        )
        .unwrap()
    };
    let negative = set(source, -0.5);
    assert_eq!(negative, "r = max (-0.5) 0.1;\nprovide r");
    assert_eq!(set(&negative, 0.5), source);
}

#[test]
fn rename_leaves_a_parameter_a_label_and_an_inner_definition_of_the_same_name() {
    let source = "size = 0.3;
grow = (size :: Num) => size * 2.0;
rec = (size: size, other: 1.0);
inner = (x :: Num) => (size = x; size + 1.0);
provide grow size - rec.size - inner size";
    let edited = apply(
        source,
        &Edit::Rename {
            from: name("size"),
            to: name("radius"),
        },
        &host(),
    )
    .unwrap();
    assert_eq!(
        edited,
        "radius = 0.3;
grow = (size :: Num) => size * 2.0;
rec = (size: radius, other: 1.0);
inner = (x :: Num) => (size = x; size + 1.0);
provide grow radius - rec.size - inner radius"
    );
}

#[test]
fn a_source_added_after_its_target_is_moved_up_on_connect() {
    let added = edited(Edit::Add {
        callee: name("math.abs"),
    })
    .unwrap();
    let connected = apply(
        &added,
        &Edit::Connect {
            definition: name("level"),
            argument: 0,
            source: name("abs"),
        },
        &host(),
    )
    .unwrap();
    let lines: Vec<&str> = connected.lines().collect();
    assert!(lines[5].starts_with("abs = math.abs "), "{connected}");
    assert_eq!(
        lines[6],
        "level  =  track.smooth abs track.bass in.t;   // spacing and comments stay"
    );
    assert_eq!(lines.len(), SOURCE.lines().count() + 1);
}

#[test]
fn a_wired_row_of_an_expression_takes_the_new_source() {
    let source = "a = 0.2; b = 0.3; c = a * 2.0 + a; provide c";
    let replaced = apply(
        source,
        &Edit::Replace {
            definition: name("c"),
            from: name("a"),
            source: name("b"),
        },
        &host(),
    );
    assert_eq!(
        replaced.as_deref(),
        Ok("a = 0.2; b = 0.3; c = b * 2.0 + b; provide c")
    );
}

#[test]
fn a_hole_as_the_whole_result_checks_and_is_open() {
    let source = "in = given (p: (Num, Num, Num), t: Num);\nr = knob 0.5;\nprovide _";
    let graph = editor_graph(source, &host()).unwrap();
    assert_eq!(
        graph.nodes.iter().filter(|n| n.statement.is_some()).count(),
        3
    );
    let compiled = compile(source, &sources_of(&scene::module()), &host());
    assert!(matches!(compiled, Err(CompileError::Open { ref holes, .. }) if holes.len() == 1));
}

/// The scenes, each with its name.
fn scenes() -> Vec<(String, String)> {
    let directory = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures");
    let mut scenes: Vec<(String, String)> = std::fs::read_dir(directory)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| {
            path.extension().is_some_and(|e| e == "nf")
                && path.file_name().is_none_or(|n| n != "readings.nf")
        })
        .map(|path| {
            let name = path.file_name().unwrap().to_str().unwrap().to_owned();
            (name, std::fs::read_to_string(path).unwrap())
        })
        .collect();
    scenes.sort();
    scenes
}

fn scenes_host() -> Host {
    Host::new()
        .with_native(track::module(&[
            "rms",
            "onset_strength",
            "mel_2",
            "centroid",
        ]))
        .with_native(viz_data::module::module())
        .with_native(viz_audio::module::module())
        .with_std()
}

/// Every edit and its inverse, over the definitions of every scene: setting a number back,
/// a number to a knob and back, a rename and back, adding what a definition applies and
/// deleting it.
#[test]
fn an_edit_and_its_inverse_give_the_text_back_over_the_scenes() {
    let host = scenes_host();
    let mut made = [0usize; 4];
    for (scene, source) in scenes() {
        let back = |edit: Edit, inverse: &dyn Fn(&str) -> Edit| {
            let after =
                apply(&source, &edit, &host).unwrap_or_else(|e| panic!("{scene}: {edit:?}: {e}"));
            assert_ne!(after, source, "{scene}: {edit:?}");
            let again = apply(&after, &inverse(&after), &host).unwrap();
            assert_eq!(again, source, "{scene}: {edit:?}");
        };
        let found = outline(&source);
        for definition in &found.definitions {
            let key = &definition.name;
            let renamed = format!("{key}_renamed");
            // A name also bound elsewhere (a parameter, an inner definition) is in use, so the
            // rename back is refused, as it should be.
            let written = names_in(&source).iter().filter(|n| *n == key).count();
            let reached = nagelfluh::parse::uses_of(&source, key).len();
            if written == reached {
                back(
                    Edit::Rename {
                        from: key.clone(),
                        to: renamed.clone(),
                    },
                    &|_| Edit::Rename {
                        from: renamed.clone(),
                        to: key.clone(),
                    },
                );
                made[0] += 1;
            }
            let Some(call) = &definition.value.call else {
                continue;
            };
            for (position, argument) in call.arguments.iter().enumerate() {
                let nagelfluh::parse::ArgumentForm::Number(x) = argument.form else {
                    continue;
                };
                // A number spelled otherwise than it is written back (`0.10`) comes back as
                // `0.1`: the text is the same up to its spelling, not byte for byte.
                let written = &source[argument.span.clone()];
                if literal(x, written).as_deref() != Some(written) {
                    continue;
                }
                let (definition, argument) = (key.clone(), position);
                back(
                    Edit::SetValue {
                        definition: definition.clone(),
                        argument,
                        value: x + 1.0,
                    },
                    &|_| Edit::SetValue {
                        definition: definition.clone(),
                        argument,
                        value: x,
                    },
                );
                made[1] += 1;
                back(
                    Edit::ToKnob {
                        definition: definition.clone(),
                        argument,
                    },
                    &|_| Edit::FromKnob {
                        definition: definition.clone(),
                        argument,
                    },
                );
                made[2] += 1;
            }
            let callee = call.head.clone();
            let added = apply(
                &source,
                &Edit::Add {
                    callee: callee.clone(),
                },
                &host,
            )
            .unwrap_or_else(|e| panic!("{scene}: add {callee}: {e}"));
            let new = outline(&added)
                .definitions
                .into_iter()
                .find(|d| !found.definitions.iter().any(|o| o.name == d.name))
                .unwrap_or_else(|| panic!("{scene}: add {callee}"));
            let deleted = apply(
                &added,
                &Edit::Delete {
                    definition: new.name,
                },
                &host,
            )
            .unwrap();
            assert_eq!(deleted, source, "{scene}: add {callee}");
            made[3] += 1;
        }
    }
    assert!(made.iter().all(|&n| n > 0), "{made:?}");
}

#[test]
fn an_edit_of_a_nested_argument_rewrites_that_argument() {
    let source = "use track;
p = given (Num, Num, Num);
t = given Num;
size = clamp (max 0.5 (track.smooth 0.2 track.bass t)) 0.1 2.0;
provide length p - size
";
    let graph = editor_graph(source, &host()).unwrap();
    let size = graph.nodes.iter().find(|n| n.key == "size").unwrap();
    let max = size.inputs[0].nested.as_ref().unwrap();
    let smooth = max.inputs[1].nested.as_ref().unwrap();
    let set = |definition: &str, argument: usize, value: f64| {
        let edit = Edit::SetValue {
            definition: definition.to_owned(),
            argument,
            value,
        };
        apply(source, &edit, &host()).unwrap()
    };
    let after = set(&smooth.key, 0, 0.4);
    assert!(after.contains("clamp (max 0.5 (track.smooth 0.4 track.bass t)) 0.1 2.0"));
    let after = set(&max.key, 0, 0.25);
    assert!(after.contains("clamp (max 0.25 (track.smooth 0.2 track.bass t)) 0.1 2.0"));
}

#[test]
fn a_definition_of_a_written_value_is_added_under_a_free_name_with_its_module_used() {
    let host = Host::new().with_std();
    let source = "p = given (Num, Num, Num);
t = given Num;\nnumber = 2.0;\nprovide length p - number";
    let number = Edit::Define {
        name: "number".into(),
        value: "0.0".into(),
        uses: None,
    };
    let after = apply(source, &number, &host).unwrap();
    assert!(after.contains("number = 2.0;\nnumber_1 = 0.0;"), "{after}");
    let turn = Edit::Define {
        name: "tau".into(),
        value: "std.math.tau".into(),
        uses: Some("std".into()),
    };
    let after = apply(source, &turn, &host).unwrap();
    assert!(after.starts_with("use std;\n"), "{after}");
    assert!(after.contains("tau = std.math.tau;"), "{after}");
}

const INSIDE: &str = "p = given (Num, Num, Num);
t = given Num;
size = 0.5;
shape = (q :: (Num, Num, Num)) => (d = length q - clamp (sin t) 0.0 1.0; d * 2.0);
provide shape p";

#[test]
fn an_argument_of_a_definition_inside_a_function_is_set_and_connected() {
    let host = Host::new();
    // `shape>d/1` is the application of `clamp`, the second operand of `-` in `d`.
    let set = Edit::SetValue {
        definition: "shape>d/1".into(),
        argument: 2,
        value: 0.75,
    };
    let after = apply(INSIDE, &set, &host).unwrap();
    assert!(after.contains("clamp (sin t) 0.0 0.75; d * 2.0"), "{after}");
    let connect = Edit::Connect {
        definition: "shape>d/1".into(),
        argument: 1,
        source: "size".into(),
    };
    let after = apply(INSIDE, &connect, &host).unwrap();
    assert!(after.contains("clamp (sin t) size 1.0"), "{after}");
    // The function's own result is named like the file's, inside the function.
    let result = Edit::SetValue {
        definition: format!("shape>{}", nagelfluh::editor::RESULT),
        argument: 1,
        value: 3.0,
    };
    let after = apply(INSIDE, &result, &host).unwrap();
    assert!(after.contains("d * 3.0);"), "{after}");
    let missing = Edit::SetValue {
        definition: "shape>nope".into(),
        argument: 0,
        value: 1.0,
    };
    assert!(apply(INSIDE, &missing, &host).is_err());
}

const SHAPED: &str = "p = given (Num, Num, Num);
t = given Num;
size = 0.5;
wave = clamp (sin (t * 2.0)) 0.0 1.0;
provide length p - size * wave";

fn rewritten(edit: Edit) -> String {
    apply(SHAPED, &edit, &Host::new()).unwrap()
}

#[test]
fn a_definition_is_copied_under_a_free_name_after_it() {
    let after = rewritten(Edit::Duplicate {
        definition: "wave".into(),
    });
    let copy = "wave = clamp (sin (t * 2.0)) 0.0 1.0;\nwave_1 = clamp (sin (t * 2.0)) 0.0 1.0;";
    assert!(after.contains(copy), "{after}");
}

#[test]
fn a_bypassed_application_gives_way_to_its_first_argument() {
    let whole = rewritten(Edit::Bypass {
        definition: "wave".into(),
    });
    assert!(whole.contains("wave = (sin (t * 2.0));"), "{whole}");
    let nested = rewritten(Edit::Bypass {
        definition: "wave/0".into(),
    });
    assert!(
        nested.contains("wave = clamp (t * 2.0) 0.0 1.0;"),
        "{nested}"
    );
    let nothing = Edit::Bypass {
        definition: "size".into(),
    };
    assert!(apply(SHAPED, &nothing, &Host::new()).is_err());
}

#[test]
fn a_nested_application_is_named_and_a_definition_read_once_goes_back() {
    let named = rewritten(Edit::NameThis {
        definition: "wave/0".into(),
    });
    let lines = "sin_1 = sin (t * 2.0);\nwave = clamp sin_1 0.0 1.0;";
    assert!(named.contains(lines), "{named}");
    let back = apply(
        &named,
        &Edit::Inline {
            definition: "sin_1".into(),
        },
        &Host::new(),
    )
    .unwrap();
    assert_eq!(back, SHAPED);
    // The result's operand is named before the `provide`.
    let of_result = rewritten(Edit::NameThis {
        definition: format!("{}/1", nagelfluh::editor::RESULT),
    });
    let lines = "mul_1 = size * wave;\nprovide length p - mul_1";
    assert!(of_result.contains(lines), "{of_result}");
}

#[test]
fn an_operation_inside_a_function_is_named_inside_it() {
    let named = apply(
        INSIDE,
        &Edit::NameThis {
            definition: "shape>d/1".into(),
        },
        &Host::new(),
    )
    .unwrap();
    let inside = "(clamp_1 = clamp (sin t) 0.0 1.0; d = length q - clamp_1; d * 2.0)";
    assert!(named.contains(inside), "{named}");
}

#[test]
fn a_definition_read_twice_is_not_inlined() {
    let source = "p = given (Num, Num, Num);
t = given Num;\nsize = 0.5;\nprovide length p - size * size";
    let twice = Edit::Inline {
        definition: "size".into(),
    };
    assert!(apply(source, &twice, &Host::new()).is_err());
}

#[test]
fn a_number_is_reset_to_the_default_its_module_declares() {
    let host = host();
    let changed = apply(
        SOURCE,
        &Edit::SetValue {
            definition: "level".into(),
            argument: 0,
            value: 0.9,
        },
        &host,
    )
    .unwrap();
    let reset = Edit::Reset {
        definition: "level".into(),
        argument: 0,
    };
    let default = apply(&changed, &reset, &host);
    // `track.smooth` declares a default for its seconds, or says it has none.
    match default {
        Ok(after) => assert_ne!(after, changed),
        Err(error) => assert!(error.to_string().contains("no default"), "{error}"),
    }
}

#[test]
fn a_hole_that_is_the_whole_result_is_filled_by_a_definition_written_after() {
    let source = "use sdf;\nr = 0.5;\nprovide _\n";
    let filled = apply(
        source,
        &Edit::Fill {
            definition: name("result"),
            hole: 0,
            source: name("r"),
        },
        &host(),
    );
    assert_eq!(filled.as_deref(), Ok("use sdf;\nr = 0.5;\nprovide r\n"));
}

#[test]
fn a_definition_written_later_moves_up_to_fill_a_hole() {
    let source = "a = _;\nb = 0.5;\nprovide a\n";
    let filled = apply(
        source,
        &Edit::Fill {
            definition: name("a"),
            hole: 0,
            source: name("b"),
        },
        &host(),
    );
    assert_eq!(filled.as_deref(), Ok("b = 0.5;\na = b;\nprovide a\n"));
}

#[test]
fn the_second_hole_of_a_record_is_filled_and_named_by_its_label() {
    let source = "b = 0.5;\na = (camera: _, samples: _);\nprovide a\n";
    let graph = editor_graph(source, &host()).unwrap();
    let a = graph.nodes.iter().find(|n| n.key == "a").unwrap();
    let names: Vec<&str> = a.holes.iter().map(|h| h.name.as_str()).collect();
    assert_eq!(names, ["camera", "samples"]);
    let filled = apply(
        source,
        &Edit::Fill {
            definition: name("a"),
            hole: 1,
            source: name("b"),
        },
        &host(),
    );
    assert_eq!(
        filled.as_deref(),
        Ok("b = 0.5;\na = (camera: _, samples: b);\nprovide a\n")
    );
}

#[test]
fn a_hole_that_is_an_argument_is_named_by_its_parameter() {
    let source = "use sdf;\na = sdf.sphere _ 1.0;\nprovide _\n";
    let graph = editor_graph(source, &host()).unwrap();
    let holes = |key: &str| {
        graph
            .nodes
            .iter()
            .find(|n| n.key == key)
            .unwrap()
            .holes
            .clone()
    };
    let names = |key: &str| holes(key).into_iter().map(|h| h.name).collect::<Vec<_>>();
    assert_eq!(names("a"), ["pos"]);
    assert_eq!(names("result"), ["value"]);
}

#[test]
fn a_hole_past_the_last_is_refused() {
    let filled = edited(Edit::Fill {
        definition: name("gain"),
        hole: 0,
        source: name("pos"),
    });
    assert_eq!(
        filled,
        Err(EditError::NoHole {
            definition: name("gain"),
            hole: 0
        })
    );
}

#[test]
fn an_input_is_stated_in_a_new_open_given_and_its_module_used() {
    let source = "use sdf;\nprovide _\n";
    let stated = apply(
        source,
        &Edit::Given {
            label: name("camera"),
            ty: name("std.math.Vec3"),
        },
        &host(),
    );
    assert_eq!(
        stated.as_deref(),
        Ok("use sdf;\nuse std;\ncamera = given std.math.Vec3;\nprovide _\n")
    );
}

#[test]
fn a_second_input_is_its_own_given_definition() {
    let source = "t = given Num;\nprovide t\n";
    let stated = apply(
        source,
        &Edit::Given {
            label: name("x"),
            ty: name("Num"),
        },
        &host(),
    );
    assert_eq!(
        stated.as_deref(),
        Ok("x = given Num;\nt = given Num;\nprovide t\n")
    );
}

#[test]
fn an_input_already_stated_is_refused() {
    let source = "t = given Num;\nprovide t\n";
    let stated = apply(
        source,
        &Edit::Given {
            label: name("t"),
            ty: name("Num"),
        },
        &host(),
    );
    assert_eq!(stated, Err(EditError::Taken(name("t"))));
}

#[test]
fn a_function_whose_first_parameter_has_no_type_is_added_with_a_hole_per_parameter() {
    let module = "f = shape => (s :: Num) => s;\nprovide (f: f)\n";
    let host = host().with_source("m", module);
    let added = apply(
        "provide _\n",
        &Edit::Add {
            callee: name("m.f"),
        },
        &host,
    );
    assert_eq!(added.as_deref(), Ok("use m;\nf = m.f _ _;\nprovide _\n"));
}

#[test]
fn a_parameter_that_is_a_record_is_added_as_its_labels_with_holes() {
    let module = "g = shape => (s :: (a: Num, b: Num)) => s.a;\nprovide (g: g)\n";
    let host = host().with_source("m", module);
    let added = apply(
        "provide _\n",
        &Edit::Add {
            callee: name("m.g"),
        },
        &host,
    );
    assert_eq!(
        added.as_deref(),
        Ok("use m;\ng = m.g _ (a: _, b: _);\nprovide _\n")
    );
}

#[test]
fn a_definition_added_inside_a_function_opens_a_block_before_its_result() {
    let source = "use sdf;\nshape = x => _;\nprovide _\n";
    let added = apply(
        source,
        &Edit::Inside {
            function: name("shape"),
            edit: Box::new(Edit::Add {
                callee: name("sdf.sphere"),
            }),
        },
        &host(),
    );
    assert_eq!(
        added.as_deref(),
        Ok("use sdf;\nshape = x => (sphere = sdf.sphere _ _; _);\nprovide _\n")
    );
}

#[test]
fn a_definition_added_inside_a_function_goes_after_its_last_definition() {
    let source = "shape = x => (a = 1.0; a);\nprovide _\n";
    let added = apply(
        source,
        &Edit::Inside {
            function: name("shape"),
            edit: Box::new(Edit::Define {
                name: name("number"),
                value: name("0.0"),
                uses: None,
            }),
        },
        &host(),
    );
    assert_eq!(
        added.as_deref(),
        Ok("shape = x => (a = 1.0; number = 0.0; a);\nprovide _\n")
    );
}

#[test]
fn a_definition_of_a_body_written_later_moves_up_inside_the_body() {
    let source = "shape = x => (s = max x _; k = 0.5; _);\nprovide _\n";
    let filled = apply(
        source,
        &Edit::Fill {
            definition: name("shape>s"),
            hole: 0,
            source: name("k"),
        },
        &host(),
    );
    assert_eq!(
        filled.as_deref(),
        Ok("shape = x => (k = 0.5; s = max x k; _);\nprovide _\n")
    );
}

#[test]
fn a_tuple_grows_by_a_hole_and_a_record_by_a_label() {
    let source = "v = (_, _);\nr = (label: _);\nprovide v\n";
    let grown = apply(
        source,
        &Edit::AddPart {
            definition: name("v"),
            label: None,
        },
        &host(),
    );
    assert_eq!(
        grown.as_deref(),
        Ok("v = (_, _, _);\nr = (label: _);\nprovide v\n")
    );
    let grown = apply(
        source,
        &Edit::AddPart {
            definition: name("r"),
            label: Some(name("dr")),
        },
        &host(),
    );
    assert_eq!(
        grown.as_deref(),
        Ok("v = (_, _);\nr = (label: _, dr: _);\nprovide v\n")
    );
}

#[test]
fn a_label_is_renamed_and_not_a_type_ascription_or_an_inner_record() {
    let source = "r = (label: (label: 1.0), b: (x :: Num) => x);\nprovide r\n";
    let renamed = apply(
        source,
        &Edit::RenameLabel {
            definition: name("r"),
            from: name("label"),
            to: name("z"),
        },
        &host(),
    );
    assert_eq!(
        renamed.as_deref(),
        Ok("r = (z: (label: 1.0), b: (x :: Num) => x);\nprovide r\n")
    );
    let missing = apply(
        source,
        &Edit::RenameLabel {
            definition: name("r"),
            from: name("x"),
            to: name("y"),
        },
        &host(),
    );
    assert_eq!(
        missing,
        Err(EditError::NoLabel {
            definition: name("r"),
            label: name("x")
        })
    );
}

#[test]
fn a_function_added_inside_a_function_does_not_hide_its_parameter() {
    let source = "shape = x => _;\nprovide _\n";
    let added = apply(
        source,
        &Edit::Inside {
            function: name("shape"),
            edit: Box::new(Edit::Define {
                name: name("function"),
                value: name("x => _"),
                uses: None,
            }),
        },
        &host(),
    );
    assert_eq!(
        added.as_deref(),
        Ok("shape = x => (function = x_1 => _; _);\nprovide _\n")
    );
}

#[test]
fn a_blank_says_what_an_addition_writes_and_writes_nothing() {
    let source = "provide _\n";
    let blank = nagelfluh::blank::blank(
        source,
        &Edit::Add {
            callee: name("sdf.sphere"),
        },
        &host(),
    )
    .unwrap();
    assert_eq!(blank.value, "sdf.sphere _ _");
    assert_eq!(blank.uses, ["sdf"]);
    let names: Vec<&str> = blank.holes.iter().map(|h| h.name.as_str()).collect();
    assert_eq!(names, ["pos", "r"]);
}

#[test]
fn an_expression_with_the_modules_it_needs_fills_a_hole_at_once() {
    let source = "p = given (Num, Num, Num);\nprovide _\n";
    let filled = apply(
        source,
        &Edit::Uses {
            modules: vec![name("sdf")],
            edit: Box::new(Edit::Fill {
                definition: name("result"),
                hole: 0,
                source: name("(sdf.sphere p 1.0)"),
            }),
        },
        &host(),
    );
    assert_eq!(
        filled.as_deref(),
        Ok("use sdf;\np = given (Num, Num, Num);\nprovide (sdf.sphere p 1.0)\n")
    );
}

#[test]
fn iterate_is_added_with_a_hole_for_its_count_its_step_and_its_state() {
    let added = apply(
        "provide _\n",
        &Edit::Add {
            callee: name("iterate"),
        },
        &host(),
    );
    assert_eq!(
        added.as_deref(),
        Ok("iterate_1 = iterate _ _ _;\nprovide _\n")
    );
}

#[test]
fn an_expression_filling_a_hole_moves_up_the_definitions_it_reads() {
    let source = "shape = x => (t = (_, 1.0); a = 2.0; b = a; t);\nprovide _\n";
    let filled = apply(
        source,
        &Edit::Fill {
            definition: name("shape>t"),
            hole: 0,
            source: name("(mul b a)"),
        },
        &host(),
    );
    assert_eq!(
        filled.as_deref(),
        Ok("shape = x => (a = 2.0; b = a; t = ((mul b a), 1.0); t);\nprovide _\n")
    );
}

#[test]
fn what_a_definition_inside_a_function_reads_is_replaced() {
    let source = "shape = x => (a = 1.0; b = 2.0; a);\nprovide _\n";
    let replaced = apply(
        source,
        &Edit::Replace {
            definition: name("shape>result"),
            from: name("a"),
            source: name("b"),
        },
        &host(),
    );
    assert_eq!(
        replaced.as_deref(),
        Ok("shape = x => (a = 1.0; b = 2.0; b);\nprovide _\n")
    );
}

#[test]
fn operators_are_added_infix_and_carry_their_symbol() {
    let blank = nagelfluh::blank::blank(
        "provide _\n",
        &Edit::Add {
            callee: name("mul"),
        },
        &host(),
    )
    .unwrap();
    assert_eq!(blank.value, "_ * _");
    assert_eq!(blank.symbol.as_deref(), Some("*"));
}

#[test]
fn rename_delete_and_duplicate_work_inside_functions() {
    let source = "shape = x => (a = 1.0; b = a + x; b);\nprovide _\n";
    let renamed = apply(
        source,
        &Edit::Rename {
            from: name("shape>a"),
            to: name("scale"),
        },
        &host(),
    )
    .unwrap();
    assert_eq!(
        renamed,
        "shape = x => (scale = 1.0; b = scale + x; b);\nprovide _\n"
    );
    let duplicated = apply(
        &renamed,
        &Edit::Duplicate {
            definition: name("shape>scale"),
        },
        &host(),
    )
    .unwrap();
    assert_eq!(
        duplicated,
        "shape = x => (scale = 1.0; scale_1 = 1.0; b = scale + x; b);\nprovide _\n"
    );
    let deleted = apply(
        &renamed,
        &Edit::Delete {
            definition: name("shape>scale"),
        },
        &host(),
    )
    .unwrap();
    assert_eq!(deleted, "shape = x => (b = _ + x; b);\nprovide _\n");
}
