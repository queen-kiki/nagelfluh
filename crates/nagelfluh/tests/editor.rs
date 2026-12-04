//! The editor's graph of a program: nodes by definition, rows, feeds, wires, folding.

use nagelfluh::{
    editor::{Feed, Live, NodeKind, RESULT},
    environment::Environment,
    scene::{editor_graph, lower_probe},
};

const SOURCE: &str = "
level = smooth (knob 0.2) bass t;
size = 0.3 + 0.5 * level;
box : Num 3 -> Num 1 = q => length (abs q - (size, size, size));
box p - 0.01
";

fn environment() -> Environment {
    Environment::new(&["bass".to_owned()])
}

#[test]
fn definitions_are_nodes_with_rows_wires_and_kinds() {
    let graph = editor_graph(SOURCE, &environment()).unwrap();
    let keys: Vec<&str> = graph.nodes.iter().map(|n| n.key.as_str()).collect();
    assert_eq!(keys, ["level", "size", "box", RESULT]);
    let level = &graph.nodes[0];
    assert_eq!(level.callee.as_deref(), Some("smooth"));
    assert_eq!(level.inputs[0].name, "seconds");
    assert!(matches!(level.inputs[0].feed, Feed::Knob { value, .. } if value == 0.2));
    assert_eq!(level.inputs[0].control.unit.as_deref(), Some("s"));
    assert_eq!((level.kind, level.live), (NodeKind::Number, Live::Frame));
    // Plain arithmetic is one node showing its text, with a row per definition it reads.
    let size = &graph.nodes[1];
    assert!(size.callee.is_none());
    assert_eq!(size.inputs.len(), 1);
    assert_eq!(size.inputs[0].feed, Feed::Node("level".into()));
    assert!(
        graph
            .wires
            .iter()
            .any(|w| w.from == "level" && w.to == "size")
    );
    // A function definition opens; the result reads the position.
    let inner = graph.nodes[2].inner.as_ref().unwrap();
    assert_eq!(inner.parameters[0].0, "q");
    assert_eq!(graph.nodes[3].kind, NodeKind::Field);
    assert_eq!(graph.outputs, [RESULT]);
}

#[test]
fn a_node_probe_lowers_to_its_value() {
    let graph = editor_graph(SOURCE, &environment()).unwrap();
    let probe = graph.nodes[1].probe.clone().unwrap();
    let residual = lower_probe(&probe, &environment()).unwrap();
    assert_eq!(residual.program.nodes[residual.program.result].width, 1);
}
