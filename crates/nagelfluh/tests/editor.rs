//! The editor's graph of a program: nodes by definition and input, rows, feeds, wires, types,
//! kinds from types, findings on nodes, probes; and the outline and uses it rests on, also of
//! files that do not parse.

use nagelfluh::{
    editor::{
        Alternative, EditorGraph, EditorNode, Feed, Live, MAX_STAGED, NodeKind, RESULT,
        compile_probe, editor_graph, kind_of, stage_of,
    },
    host::Host,
    kernel::{FindingKind, Severity, num_type, opaque_type, sum, tuple},
    modules::{scene, track},
    parse::{ArgumentForm, outline, uses_of},
    residual::Stage,
    scene::{Source, sources_of},
};

const SOURCE: &str = "use math;
use track;
in = given (p: (Num, Num, Num), t: Num);
level = track.smooth (knob 0.2) track.bass in.t;
size = 0.3 + 0.5 * level;
box = (q :: (Num, Num, Num)) => (d = math.abs q - (size, size, size); math.length d);
provide box in.p - 0.01
";

fn host() -> Host {
    Host::new().with_native(track::module(&["bass"])).with_std()
}

/// The modules the scenes use.
fn scenes_host() -> Host {
    Host::new()
        .with_native(track::module(&[
            "rms",
            "onset_strength",
            "mel_2",
            "centroid",
        ]))
        .with_native(viz_data::module::module())
        .with_source(viz_data::module::NAME, viz_data::module::SOURCE)
        .with_native(viz_audio::module::module())
        .with_std()
}

fn scene_source(name: &str) -> String {
    let path = format!("{}/tests/fixtures/{name}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(path).unwrap()
}

fn scene_names() -> Vec<String> {
    let scenes = std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures")).unwrap();
    let mut names: Vec<String> = scenes
        .map(|e| e.unwrap().file_name().to_str().unwrap().to_owned())
        .filter(|name| name.ends_with(".nf"))
        .collect();
    names.sort();
    names
}

fn node<'g>(graph: &'g EditorGraph, key: &str) -> &'g EditorNode {
    let found = graph.nodes.iter().find(|n| n.key == key);
    found.unwrap_or_else(|| panic!("no node {key}"))
}

#[test]
fn definitions_and_inputs_are_nodes_with_rows_wires_and_kinds() {
    let graph = editor_graph(SOURCE, &host()).unwrap();
    let keys: Vec<&str> = graph.nodes.iter().map(|n| n.key.as_str()).collect();
    assert_eq!(
        keys,
        ["given p", "given t", "in", "level", "size", "box", RESULT]
    );
    let level = node(&graph, "level");
    assert_eq!(level.callee.as_deref(), Some("track.smooth"));
    assert_eq!(level.inputs[0].name, "seconds");
    assert!(matches!(level.inputs[0].feed, Feed::Knob { value, .. } if value == 0.2));
    assert_eq!(level.inputs[2].feed, Feed::Node("given t".into()));
    assert_eq!(level.ty, "Num");
    assert_eq!(
        (level.kind, level.live),
        (NodeKind::Numbers { width: 1 }, Live::Frame)
    );
    // Arithmetic is an operation like any other: `0.3 + 0.5 * level` applies `+`, its second
    // operand the application of `*`; the node reads `level` through it.
    let size = node(&graph, "size");
    assert_eq!(size.callee.as_deref(), Some("add"));
    assert_eq!(size.inputs.len(), 2);
    assert_eq!(size.inputs[0].feed, Feed::Literal("0.3".into()));
    let product = size.inputs[1].nested.as_ref().unwrap();
    assert_eq!(product.title, "*");
    assert_eq!(product.inputs[1].feed, Feed::Node("level".into()));
    assert_eq!(size.reads, ["level"]);
    assert!(
        graph
            .wires
            .iter()
            .any(|w| w.from == "level" && w.to == "size")
    );
    // An input is a node per label, read by the definition holding it.
    assert_eq!(node(&graph, "given p").ty, "Vec3");
    assert_eq!(node(&graph, "in").kind, NodeKind::Record);
    assert_eq!(node(&graph, "in").ty, "p: (Num, Num, Num), t: Num");
    assert!(
        graph
            .wires
            .iter()
            .any(|w| w.from == "given t" && w.to == "in")
    );
    // A function definition opens, its parameter a boundary; its type is an arrow.
    let function = node(&graph, "box");
    assert_eq!(function.kind, NodeKind::Function);
    assert_eq!(function.ty, "Vec3 -> Num");
    let inner = function.inner.as_ref().unwrap();
    assert_eq!(inner.parameters, [("q".to_owned(), "Vec3".to_owned())]);
    let inside = &inner.nodes[0];
    assert_eq!(inside.ty, "Vec3");
    assert_eq!(inside.reads_parameters, [0]);
    assert!(inside.reads.contains(&"size".to_owned()));
    assert_eq!(graph.outputs, [RESULT]);
}

#[test]
fn an_application_of_a_function_has_a_row_per_argument_from_its_domain() {
    let source = "use math;
in = given (p: (Num, Num, Num));
sphere = (pos :: (Num, Num, Num)) => (r :: Num) => math.length pos - r;
d = sphere in.p 0.5;
provide d";
    let graph = editor_graph(source, &Host::new().with_std()).unwrap();
    let applied = node(&graph, "d");
    assert_eq!(applied.callee.as_deref(), Some("sphere"));
    let rows: Vec<(&str, &str)> = applied
        .inputs
        .iter()
        .map(|r| (r.name.as_str(), r.ty.as_str()))
        .collect();
    assert_eq!(rows, [("pos", "Num, Num, Num"), ("r", "Num")]);
    assert_eq!(applied.inputs[1].feed, Feed::Literal("0.5".into()));
    assert_eq!(applied.inputs[1].argument, Some(1));
    assert_eq!(node(&graph, "sphere").ty, "Vec3 -> Num -> Num");
}

#[test]
fn records_print_as_records() {
    let graph = editor_graph("r = (z: 1.0, dr: 2.0);\nprovide r.z", &Host::new()).unwrap();
    let record = node(&graph, "r");
    assert_eq!(record.kind, NodeKind::Record);
    assert!(record.ty.starts_with("z: "), "{}", record.ty);
}

#[test]
fn the_kind_comes_from_the_type_and_a_modules_colour_role() {
    let number = num_type(1);
    let three = tuple(&[number.clone(), number.clone(), number.clone()]).unwrap();
    assert_eq!(kind_of(&three), NodeKind::Numbers { width: 3 });
    assert_eq!(kind_of(&sum(&[]).unwrap()), NodeKind::Nothing);
    let either = sum(&[number.clone(), opaque_type("data", "Sound", 1)]).unwrap();
    assert_eq!(kind_of(&either), NodeKind::Sum { alternatives: 2 });
    assert_eq!(kind_of(&opaque_type("data", "Sound", 1)), NodeKind::Track);
    // A value takes the style its module states for its type in `canvas_style`.
    let graph = editor_graph(&scene_source("low_kick.nf"), &scenes_host()).unwrap();
    let sound = node(&graph, "given sound");
    assert_eq!(sound.kind, NodeKind::Track);
    let style = sound.style.as_ref().unwrap();
    assert_eq!(style.colour.as_deref(), Some("green"));
    assert_eq!(style.preview, None);
}

#[test]
fn every_scene_has_a_graph_and_every_node_a_type() {
    let host = scenes_host();
    for name in scene_names() {
        let source = scene_source(&name);
        let graph = editor_graph(&source, &host).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert!(graph.errors.is_empty(), "{name}: {:?}", graph.errors);
        let inner = graph.nodes.iter().filter_map(|n| n.inner.as_ref());
        let all = graph.nodes.iter().chain(inner.flat_map(|g| &g.nodes));
        for node in all {
            assert!(!node.ty.is_empty(), "{name}: {} has no type", node.key);
            assert_eq!(node.kind, kind_from_type(&node.ty), "{name}: {}", node.key);
        }
    }
}

/// The kind a type printed so has; a node's kind agrees with it whatever the node's name.
fn kind_from_type(ty: &str) -> NodeKind {
    match ty {
        "!" => NodeKind::Nothing,
        "Any" | "()" => NodeKind::Other,
        // The names `std.math` gives to tuples of numbers.
        "Vec2" => NodeKind::Numbers { width: 2 },
        "Vec3" => NodeKind::Numbers { width: 3 },
        "Vec4" => NodeKind::Numbers { width: 4 },
        t if t.contains(" | ") => NodeKind::Sum {
            alternatives: t.split(" | ").count(),
        },
        t if t.contains("->") || t.contains("=>") => NodeKind::Function,
        t if t.starts_with("Atom@") => NodeKind::Other,
        t if t.split(", ").all(|p| {
            p == "Num"
                || p == "Int"
                || p.strip_suffix("@1")
                    .is_some_and(|n| n.parse::<f64>().is_ok())
        }) =>
        {
            NodeKind::Numbers {
                width: t.split(", ").count(),
            }
        }
        t if t.contains(": ") => NodeKind::Record,
        t if t.contains('@') => NodeKind::Other,
        _ => NodeKind::Track,
    }
}

#[test]
fn no_kind_is_decided_by_a_name() {
    // The same program under other names gives the same kinds, roles and live views.
    let host = scenes_host();
    for name in scene_names() {
        let source = scene_source(&name);
        let graph = editor_graph(&source, &host).unwrap();
        let renamed_source = renamed_definitions(&source, &graph);
        let renamed = editor_graph(&renamed_source, &host).unwrap();
        let shape = |g: &EditorGraph| -> Vec<_> {
            every_node(g)
                .iter()
                .map(|n| {
                    let labels = n.labels.clone();
                    let staged = without_identities(&n.staged);
                    let reading = (n.depends.clone(), staged, n.alternatives.clone());
                    (
                        n.kind,
                        n.style.clone(),
                        n.live,
                        n.ty.clone(),
                        labels,
                        reading,
                    )
                })
                .collect()
        };
        assert_eq!(shape(&graph), shape(&renamed), "{name}");
    }
}

/// `staged` with the numbers of its unknowns taken off: each run draws fresh ones.
fn without_identities(staged: &str) -> String {
    let mut out = String::new();
    let mut after_mark = false;
    for c in staged.chars() {
        if !(after_mark && c.is_ascii_digit()) {
            out.push(c);
        }
        after_mark = c == '?' || (after_mark && c.is_ascii_digit());
    }
    out
}

/// `source` with every top-level definition renamed `n0`, `n1`, ..
fn renamed_definitions(source: &str, graph: &EditorGraph) -> String {
    let mut renamed = source.to_owned();
    let definitions: Vec<String> = graph
        .nodes
        .iter()
        .filter(|n| n.statement.is_some() && n.key != RESULT && !n.key.starts_with("given "))
        .map(|n| n.key.clone())
        .collect();
    for (position, name) in definitions.iter().enumerate() {
        let mut spans = uses_of(&renamed, name);
        spans.reverse();
        for span in spans {
            renamed.replace_range(span, &format!("zz{position}"));
        }
    }
    renamed
}

#[test]
fn a_probe_of_every_number_valued_node_of_kick_box_compiles() {
    let host = scenes_host();
    let graph = editor_graph(&scene_source("kick_box.nf"), &host).unwrap();
    let sources = sources_of(&scene::module());
    let mut probed = 0;
    for node in &graph.nodes {
        let NodeKind::Numbers { width } = node.kind else {
            continue;
        };
        if node.probe.is_none() {
            continue;
        }
        let compiled =
            compile_probe(node, &sources, &host).unwrap_or_else(|e| panic!("{}: {e}", node.key));
        assert_eq!(compiled.len(), width, "{}", node.key);
        probed += 1;
    }
    assert!(probed >= 6, "{probed}");
}

#[test]
fn a_probe_of_what_is_no_number_cannot_show() {
    let graph = editor_graph(SOURCE, &host()).unwrap();
    let sources = sources_of(&scene::module());
    let error = compile_probe(node(&graph, "in"), &sources, &host()).unwrap_err();
    assert!(matches!(
        error,
        nagelfluh::editor::ProbeError::CannotShow {
            kind: NodeKind::Record,
            ..
        }
    ));
    let low_kick = editor_graph(&scene_source("low_kick.nf"), &scenes_host()).unwrap();
    let mut sources = sources;
    sources.push(Source {
        label: "sound".into(),
        name: "sound".into(),
        width: 1,
        stage: Stage::Track,
    });
    let kick = compile_probe(node(&low_kick, "kick"), &sources, &scenes_host()).unwrap();
    assert_eq!(kick.len(), 1);
}

#[test]
fn findings_sit_on_the_nodes_they_fall_in() {
    let source = "in = given (t: Num);\nok = in.t + 1.0;\nbad = in.missing;\nprovide ok";
    let graph = editor_graph(source, &Host::new()).unwrap();
    assert!(node(&graph, "ok").findings.is_empty());
    let bad = node(&graph, "bad");
    assert!(
        bad.findings
            .iter()
            .any(|f| f.kind == FindingKind::LabelMissing && f.span.is_some()),
        "{:?}",
        bad.findings
    );
    assert_eq!(bad.kind, NodeKind::Nothing);
}

#[test]
fn a_program_with_holes_has_a_graph_and_a_hole_is_a_missing_row() {
    let source = "r = knob 0.5;\nd = max _ r;\nprovide _";
    let graph = editor_graph(source, &Host::new()).unwrap();
    assert_eq!(graph.nodes.len(), 3);
    assert_eq!(node(&graph, "d").inputs[0].feed, Feed::Missing);
    assert_eq!(node(&graph, "d").inputs[1].feed, Feed::Node("r".into()));
}

const BROKEN: &str = "use track;
use math;
a = 1.0;
b = a + 2.0;
c = (a, b;
d = b * 3.0;
e = math.sin d;
provide e";

#[test]
fn the_outline_of_a_file_with_a_syntax_error_keeps_the_definitions_around_it() {
    let found = outline(BROKEN);
    assert!(!found.errors.is_empty());
    let names: Vec<&str> = found.definitions.iter().map(|d| d.name.as_str()).collect();
    assert_eq!(names, ["a", "b", "c", "d", "e"]);
    assert_eq!(found.uses[0].name, "track");
    let e = &found.definitions[4];
    assert_eq!(&BROKEN[e.statement_span.clone()], "e = math.sin d;");
    let call = e.value.call.as_ref().unwrap();
    assert_eq!(call.head, "math.sin");
    assert_eq!(call.arguments[0].form, ArgumentForm::Name("d".into()));
    assert!(found.provided.is_some());
    // `b` is read by `d`, and by `c`, whose value did not parse.
    let uses: Vec<&str> = uses_of(BROKEN, "b")
        .iter()
        .map(|s| &BROKEN[s.clone()])
        .collect();
    assert_eq!(uses, ["b", "b"]);
    let graph = editor_graph(BROKEN, &host()).unwrap();
    assert!(!graph.errors.is_empty());
    assert_eq!(node(&graph, "e").kind, NodeKind::Numbers { width: 1 });
}

#[test]
fn a_line_that_is_no_definition_is_skipped() {
    let source = "a = 1.0;\nthis is not one;\nb = a;\nprovide b";
    let found = outline(source);
    let names: Vec<&str> = found.definitions.iter().map(|d| d.name.as_str()).collect();
    assert_eq!(names, ["a", "b"]);
    assert_eq!(found.errors.len(), 1);
    assert_eq!(uses_of(source, "a").len(), 2);
}

#[test]
fn the_outline_has_arguments_knobs_holes_and_the_provide() {
    let source = "f = clamp (knob 0.3 (max: 1.0)) _ 2.0;\nprovide f";
    let found = outline(source);
    let call = found.definitions[0].value.call.as_ref().unwrap();
    let written: Vec<&str> = call
        .arguments
        .iter()
        .map(|a| &source[a.span.clone()])
        .collect();
    assert_eq!(written, ["(knob 0.3 (max: 1.0))", "_", "2.0"]);
    assert!(matches!(call.arguments[0].form, ArgumentForm::Knob(_)));
    assert_eq!(found.knobs.len(), 1);
    assert_eq!(&source[found.knobs[0].span.clone()], "0.3");
    assert_eq!(found.holes.len(), 1);
    let provided = found.provided.unwrap();
    assert_eq!(&source[provided.statement_span], "provide f");
}

#[test]
fn uses_of_a_name_skip_parameters_labels_and_inner_definitions() {
    let source = "size = 0.3;
grow = (size :: Num) => size * 2.0;
rec = (size: size, other: 1.0);
inner = (x :: Num) => (size = x; size + 1.0);
provide grow size - rec.size - inner size";
    let uses: Vec<usize> = uses_of(source, "size").iter().map(|s| s.start).collect();
    let lines: Vec<&str> = uses
        .iter()
        .map(|&at| source[..at].lines().last().unwrap_or(""))
        .collect();
    assert_eq!(uses.len(), 4, "{lines:?}");
}

/// What a node depends on comes from its value: the inputs its value, run on unknowns of them,
/// reads; its stage from theirs.
#[test]
fn a_node_depends_on_the_inputs_its_value_reads() {
    let source = "use math;
use track;
in = given (p: (Num, Num, Num), t: Num);
two = 1.0 + 1.0;
level = track.smooth 0.2 track.bass in.t;
size = 0.3 + 0.5 * level;
inside = math.length in.p - size;
provide inside
";
    let graph = editor_graph(source, &host()).unwrap();
    let sources = sources_of(&scene::module());
    for (key, depends, stage) in [
        ("two", vec![], Stage::Constant),
        ("level", vec!["t"], Stage::Frame),
        ("size", vec!["t"], Stage::Frame),
        ("inside", vec!["p", "t"], Stage::Pixel),
        (RESULT, vec!["p", "t"], Stage::Pixel),
        ("given p", vec!["p"], Stage::Pixel),
    ] {
        let found = node(&graph, key);
        assert_eq!(found.depends, depends, "{key}");
        assert_eq!(stage_of(found, &sources), stage, "{key}");
    }
}

/// An argument `in.p` is a wire from the input node, not an expression.
#[test]
fn an_argument_reading_an_input_is_a_wire_from_it() {
    let graph = editor_graph(SOURCE, &host()).unwrap();
    assert_eq!(
        node(&graph, "level").inputs[2].feed,
        Feed::Node("given t".into())
    );
    assert!(
        graph
            .wires
            .iter()
            .any(|w| w.from == "given t" && w.to == "level" && w.input == 2)
    );
}

/// A known value's type shows each literal as its base type.
#[test]
fn a_known_value_shows_its_base_type() {
    let source = "a = 2.958;\nv = (1.0, 2.0, 3.0);\nr = (x: 1.0, s: \"t\");\nprovide a\n";
    let graph = editor_graph(source, &Host::new()).unwrap();
    assert_eq!(node(&graph, "a").ty, "Num");
    assert_eq!(node(&graph, "v").ty, "Num, Num, Num");
    assert_eq!(node(&graph, "r").ty, "x: Num, s: Text");
}

/// The nodes of a graph, the inner nodes of its functions and every nested application.
fn every_node(graph: &EditorGraph) -> Vec<&EditorNode> {
    fn with_nested<'g>(node: &'g EditorNode, into: &mut Vec<&'g EditorNode>) {
        into.push(node);
        for row in &node.inputs {
            if let Some(nested) = &row.nested {
                with_nested(nested, into);
            }
        }
        for inner in node.inner.iter().flat_map(|g| &g.nodes) {
            with_nested(inner, into);
        }
    }
    let mut all = Vec::new();
    for node in &graph.nodes {
        with_nested(node, &mut all);
    }
    all
}

fn readings() -> String {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/readings.nf");
    std::fs::read_to_string(path).unwrap()
}

#[test]
fn the_inputs_are_the_boundary_and_a_label_read_is_no_node() {
    let graph = editor_graph(&scene_source("low_kick.nf"), &scenes_host()).unwrap();
    assert_eq!(graph.inputs, ["given p", "given t", "given sound"]);
    assert_eq!(graph.outputs, [RESULT]);
    assert!(graph.nodes.iter().all(|n| n.key != "p" && n.key != "t"));
    let box_node = node(&graph, "box");
    assert!(box_node.reads.contains(&"given p".to_owned()));
}

#[test]
fn an_applied_module_has_a_row_per_label_given_and_its_members_read_as_outlets() {
    let graph = editor_graph(&scene_source("low_kick.nf"), &scenes_host()).unwrap();
    let applied = node(&graph, "a");
    let rows: Vec<_> = applied
        .inputs
        .iter()
        .map(|r| (r.name.as_str(), &r.feed))
        .collect();
    assert_eq!(rows, [("audio", &Feed::Node("given sound".into()))]);
    assert!(applied.labels.iter().any(|(l, _)| l == "mel"));
    assert_eq!(applied.outlets[..2], ["mel".to_owned(), "stft".to_owned()]);
}

#[test]
fn an_application_in_an_argument_is_a_nested_node_with_its_own_rows() {
    let graph = editor_graph(&scene_source("low_kick.nf"), &scenes_host()).unwrap();
    let low = node(&graph, "low");
    let stft = low.inputs[2].nested.as_ref().unwrap();
    assert_eq!(stft.key, "low/2");
    assert_eq!(stft.callee.as_deref(), Some("a.stft"));
    assert_eq!(stft.ty, "Spectra");
    assert_eq!(stft.depends, ["sound"]);
    let band_pass = stft.inputs[2].nested.as_ref().unwrap();
    assert_eq!(band_pass.key, "low/2/2");
    assert_eq!(band_pass.inputs[2].feed, Feed::Node("given sound".into()));
    assert_eq!(band_pass.staged, "band_pass 40 120 sound");
}

#[test]
fn a_node_carries_its_staged_form_in_terms_of_the_inputs() {
    let graph = editor_graph(&readings(), &scenes_host()).unwrap();
    assert_eq!(node(&graph, "pulse").staged, "1 + 0.2 * sin (t * 2)");
    assert_eq!(node(&graph, "shape").staged, "size: 0.4, speed: 2");
    let ball = node(&graph, "ball");
    assert!(
        ball.staged.starts_with("length (p.0, p.1, p.2)"),
        "{}",
        ball.staged
    );
    assert!(
        every_node(&graph)
            .iter()
            .all(|n| n.staged.chars().count() <= MAX_STAGED + 3)
    );
}

#[test]
fn inner_nodes_of_a_function_have_a_stage_and_a_staged_form() {
    let source = "use math;
use track;
p = given (Num, Num, Num);
t = given Num;
level = track.smooth 0.2 track.bass t;
shape = (q :: (Num, Num, Num)) => (d = math.abs q - (level, level, level); math.length d);
provide shape p";
    let graph = editor_graph(source, &host()).unwrap();
    let inner = node(&graph, "shape").inner.as_ref().unwrap();
    let d = &inner.nodes[0];
    assert_eq!(d.depends, ["t"]);
    assert!(d.staged.contains("abs"), "{}", d.staged);
}

#[test]
fn a_record_has_its_labels_with_types() {
    let graph = editor_graph(&readings(), &scenes_host()).unwrap();
    let shape = node(&graph, "shape");
    assert_eq!(
        shape.labels,
        [
            ("size".into(), "Num".into()),
            ("speed".into(), "Num".into())
        ]
    );
    assert_eq!(shape.outlets, ["speed", "size"]);
}

#[test]
fn an_application_of_a_sum_of_functions_has_its_alternatives_lit_by_the_argument() {
    let graph = editor_graph(&readings(), &scenes_host()).unwrap();
    let pulse = node(&graph, "pulse");
    assert_eq!(
        pulse.alternatives,
        [
            Alternative {
                domain: "Num".into(),
                takes: true
            },
            Alternative {
                domain: "Vec2".into(),
                takes: false
            }
        ]
    );
    assert!(node(&graph, "ball").alternatives.is_empty());
}

#[test]
fn findings_sit_on_the_feeds_they_concern() {
    let graph = editor_graph(&readings(), &scenes_host()).unwrap();
    let severity = |key: &str, row: usize| -> Vec<Severity> {
        let row = &node(&graph, key).inputs[row];
        row.findings.iter().map(|f| f.severity).collect()
    };
    assert_eq!(severity("loose", 0), [Severity::Warning]);
    assert_eq!(severity("wrong", 0), [Severity::Error]);
    assert!(severity("loose", 1).is_empty());
}

#[test]
fn a_function_of_a_module_file_has_its_parameter_names() {
    let graph = editor_graph(&readings(), &scenes_host()).unwrap();
    let names: Vec<&str> = node(&graph, "ball")
        .inputs
        .iter()
        .map(|r| r.name.as_str())
        .collect();
    assert_eq!(names, ["pos", "r"]);
}

#[test]
fn a_type_a_used_module_names_is_shown_by_that_name() {
    let host = Host::new().with_std();
    let source = "use std;
p = given (Num, Num, Num);
t = given Num;
half = p * 0.5;
provide std.math.length half";
    let graph = editor_graph(source, &host).unwrap();
    assert_eq!(node(&graph, "half").ty, "Vec3");
    assert_eq!(node(&graph, RESULT).ty, "Num");
    let plain = "p = given (Num, Num, Num);
t = given Num;\nhalf = p * 0.5;\nprovide half.0";
    let graph = editor_graph(plain, &Host::new()).unwrap();
    assert_eq!(node(&graph, "half").ty, "Num, Num, Num");
}

#[test]
fn an_operation_inside_a_function_has_its_checked_type() {
    let source = "use math;
p = given (Num, Num, Num);
t = given Num;
shape = (q :: (Num, Num, Num)) => (d = math.length (math.abs q * 2.0) - math.sin t; d);
provide shape p";
    let graph = editor_graph(source, &Host::new().with_std()).unwrap();
    let inner = node(&graph, "shape").inner.as_ref().unwrap();
    let d = &inner.nodes[0];
    assert_eq!(d.ty, "Num");
    // `d` applies `-`; its first operand is `math.length (..)`, whose argument is the product.
    let length = d.inputs[0].nested.as_ref().unwrap();
    assert_eq!(
        (length.title.as_str(), length.ty.as_str()),
        ("math.length", "Num")
    );
    let product = length.inputs[0].nested.as_ref().unwrap();
    assert_eq!((product.title.as_str(), product.ty.as_str()), ("*", "Vec3"));
    assert_eq!(product.kind, NodeKind::Numbers { width: 3 });
}
