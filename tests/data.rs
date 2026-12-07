//! Arrays: a buffer handed out by a module, seen through a layout that fits it, gives its
//! numbers by index and in order; a layout past the buffer's end is refused; rows, columns, a
//! transpose and a slice are views of the same buffer; an array has the type of its layout and
//! no other; a buffer cannot be made in a program; elements of every kind and byte order are
//! read; an array of boxed records is the record of the arrays of their fields; sizes are exact
//! past where f32 is not.

use nagelfluh::{
    host::Host,
    modules::data::buffer,
    native::{Member, NativeModule},
    parse::{
        Severity, Supply, core_environment, evaluate_parsed, main_of, parse_file, print, severity,
    },
};
use nagelfluh_core::findings::FindingKind;

/// A host serving the standard library and `fixtures`: `six`, the numbers 0 to 5 as f64, and
/// `big`, the numbers -1 and 258 as big-endian i32, and `uvw`, two records of three f64,
/// `(0, 1, 2)` and `(10, 11, 12)`, side by side.
fn host() -> Host {
    let six: Vec<u8> = (0..6).flat_map(|n| f64::from(n).to_le_bytes()).collect();
    let big: Vec<u8> = [-1_i32, 258].iter().flat_map(|n| n.to_be_bytes()).collect();
    let uvw: Vec<u8> = [0.0, 1.0, 2.0, 10.0, 11.0, 12.0_f64]
        .iter()
        .flat_map(|n| n.to_le_bytes())
        .collect();
    let fixtures = NativeModule {
        name: "fixtures".into(),
        members: vec![
            ("six".into(), Member::Value(buffer(six))),
            ("big".into(), Member::Value(buffer(big))),
            ("uvw".into(), Member::Value(buffer(uvw))),
        ],
    };
    Host::new().with_std().with_native(fixtures)
}

/// `source` run after `mod data; mod fixtures;` and a 2 × 3 array `grid` of `six`: the value
/// of its `main` and the kinds of its error findings, of the check and then of the run.
fn run(source: &str) -> (String, Vec<FindingKind>) {
    let head = "mod data;\nmod fixtures;\n\
        def grid :: Any = data.view fixtures.six (element: data.f64, shape: (2, 3), strides: (24, 8), offset: 0);\n";
    let parsed = parse_file(&format!("{head}{source}"), &core_environment(), &host()).unwrap();
    let errors = |findings: &[nagelfluh_core::findings::Finding]| -> Vec<FindingKind> {
        let errors = findings
            .iter()
            .filter(|f| severity(f.kind) == Severity::Error);
        errors.map(|f| f.kind).collect()
    };
    let checked = evaluate_parsed(&parsed, Supply::Types).unwrap();
    if !checked.findings.is_empty() {
        return (String::new(), errors(&checked.findings));
    }
    let ran = evaluate_parsed(&parsed, Supply::Values(&[])).unwrap();
    (print(&main(&ran.value)), errors(&ran.findings))
}

/// The entry `main` of the record `ran`.
fn main(ran: &nagelfluh_core::value::Value) -> nagelfluh_core::value::Value {
    main_of(ran).expect("the file has a main")
}

fn value(source: &str) -> String {
    let (value, errors) = run(source);
    assert!(errors.is_empty(), "{source}: {errors:?}");
    value
}

#[test]
fn an_array_gives_its_numbers_by_index_and_in_order() {
    assert_eq!(value("def main :: Any = data.get grid (1, 2);"), "5");
    assert_eq!(
        value("def main :: Any = data.values grid;"),
        "0, 1, 2, 3, 4, 5"
    );
    assert_eq!(
        value("def main :: Any = (data.open grid).array.layout.shape;"),
        "2, 3"
    );
}

#[test]
fn a_layout_past_the_end_of_its_buffer_is_refused() {
    let past = "def main :: Any = data.view fixtures.six (element: data.f64, shape: 7, strides: 8, offset: 0);";
    assert_eq!(
        run(past).1,
        [FindingKind::ArgumentDropped, FindingKind::Nothing]
    );
}

#[test]
fn rows_columns_transposes_and_slices_are_views() {
    assert_eq!(
        value("def main :: Any = data.values (data.row grid 1);"),
        "3, 4, 5"
    );
    assert_eq!(
        value("def main :: Any = data.values (data.column grid 2);"),
        "2, 5"
    );
    assert_eq!(
        value("def main :: Any = data.values (data.transpose grid);"),
        "0, 3, 1, 4, 2, 5"
    );
    let slice = "def main :: Any = data.values (data.slice (data.row grid 0) 1 3);";
    assert_eq!(value(slice), "1, 2");
}

#[test]
fn an_array_has_the_type_of_its_layout_and_no_other() {
    let layout = "(element: data.f64, shape: (2, 3), strides: (24, 8), offset: 0)";
    let fits = format!("def main :: Any = grid :: data.Array {layout};");
    assert!(run(&fits).1.is_empty(), "{:?}", run(&fits).1);
    let other = "def main :: Any = grid :: data.Array (element: data.f32, shape: (2, 3), strides: (24, 8), offset: 0);";
    assert_eq!(
        run(other).1,
        [FindingKind::DoesNotFit, FindingKind::Nothing]
    );
}

#[test]
fn a_buffer_cannot_be_made_in_a_program() {
    let forged = "def main :: Any = data.view (key.seal (buffer: (id: \"x\", bytes: 8))) (element: data.f64, shape: 1, strides: 8, offset: 0);";
    assert_eq!(
        run(forged).1,
        [FindingKind::ArgumentDropped, FindingKind::Nothing]
    );
}

#[test]
fn elements_of_every_kind_and_order_are_read() {
    let big = "def main :: Any = data.values (data.view fixtures.big (element: (kind: #int, bits: 32, order: #big), shape: 2, strides: 4, offset: 0));";
    assert_eq!(value(big), "-1, 258");
}

#[test]
fn an_array_of_boxed_records_is_the_record_of_the_arrays_of_their_fields() {
    let element = "{u: data.f64, v: data.f64, w: data.f64}";
    let flow = format!(
        "def flow :: Any = data.view fixtures.uvw (element: {element}, shape: 2, strides: 24, offset: 0);\n"
    );
    assert_eq!(
        value(&format!("{flow}def main :: Any = data.values flow.v;")),
        "1, 11"
    );
    assert_eq!(
        value(&format!("{flow}def main :: Any = data.values flow.w;")),
        "2, 12"
    );
    let nested = "{u: data.f64, rest: {v: data.f64, w: data.f64}}";
    let inner = format!(
        "def flow :: Any = data.view fixtures.uvw (element: {nested}, shape: 2, strides: 24, offset: 0);\n\
         def main :: Any = data.values flow.rest.w;"
    );
    assert_eq!(value(&inner), "2, 12");
}

#[test]
fn sizes_are_exact_past_where_f32_is_not() {
    let far = 1_u64 << 24;
    let mut bytes = vec![0_u8; far as usize + 8];
    bytes[far as usize + 1] = 42;
    let host = Host::new().with_std().with_native(NativeModule {
        name: "large".into(),
        members: vec![("bytes".into(), Member::Value(buffer(bytes)))],
    });
    let source = format!(
        "mod data;\nmod large;\n\
         def all :: Any = data.view large.bytes (element: data.u8, shape: {}, strides: 1, offset: 0);\n\
         def main :: Any = data.values (data.slice all {} {});",
        far + 8,
        far + 1,
        far + 2
    );
    let parsed = parse_file(&source, &core_environment(), &host).unwrap();
    let ran = evaluate_parsed(&parsed, Supply::Values(&[])).unwrap();
    assert!(ran.findings.is_empty(), "{:?}", ran.findings);
    assert_eq!(print(&main(&ran.value)), "42");
}
