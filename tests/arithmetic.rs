//! Arithmetic: the operators and the math intrinsics on numbers and vectors, in a run and in a
//! check; what a check knows of a result when it knows only the types; and what is not a
//! number or does not have the widths an operation takes.

use nagelfluh_core::findings::FindingKind;
use proptest::prelude::*;

mod support;

use nagelfluh::parse::{print, print_type};
use support::{checked, file, kinds, ran, type_of, value_of};

/// The value of the file `use math; provide <term>`, as it prints, and its findings.
fn math(term: &str) -> (String, Vec<FindingKind>) {
    let outcome = ran(&file(&format!("use math;\nprovide {term}")));
    (print(&outcome.value), kinds(&outcome))
}

#[test]
fn the_operators_compute_on_numbers() {
    let cases = [
        ("1 + 2", "3"),
        ("1 - 2", "-1"),
        ("2 * 3", "6"),
        ("1 / 4", "0.25"),
        ("-(1 + 2)", "-3"),
        ("(1 | 2) + 10", "11 | 12"),
    ];
    for (source, value) in cases {
        assert_eq!(value_of(source), (value.to_owned(), vec![]), "{source}");
    }
    // `!` is failure, wherever it is written.
    assert_eq!(value_of("! + 1"), ("!".into(), vec![FindingKind::Nothing]));
}

/// A vector is two to four numbers; an operator works component by component, a scalar for
/// every component.
#[test]
fn the_operators_work_on_vectors_by_component() {
    assert_eq!(value_of("(1, 2) + (10, 20)"), ("11, 22".into(), vec![]));
    assert_eq!(value_of("(1, 2, 3) * 2"), ("2, 4, 6".into(), vec![]));
    assert_eq!(math("math.length (3, 4)"), ("5".into(), vec![]));
    assert_eq!(math("math.dot (1, 2) (3, 4)"), ("11".into(), vec![]));
}

#[test]
fn widths_an_operation_does_not_take_together_are_dropped() {
    let found = vec![FindingKind::ArgumentDropped];
    assert_eq!(value_of("(1, 2) + (1, 2, 3)"), ("!".into(), found.clone()));
    assert_eq!(type_of("(1, 2) + (1, 2, 3)").1, found);
    assert_eq!(math("math.length 3"), ("!".into(), found.clone()));
    assert_eq!(value_of("(1, 2, 3, 4, 5) + 1"), ("!".into(), found));
}

#[test]
fn what_is_not_a_number_does_not_fit_an_operator() {
    for source in ["1 + #a", "\"a\" * 2", "-{1}", "1 + 2@1"] {
        let (value, found) = value_of(source);
        assert_eq!(
            (value.as_str(), found),
            ("!", vec![FindingKind::ArgumentDropped]),
            "{source}"
        );
    }
}

/// Of a type a check knows the type of the result: whole numbers stay whole where the
/// operation keeps them, and a vector keeps its width.
#[test]
fn a_check_gives_the_type_of_a_result() {
    let typed = |term: &str| {
        let source =
            format!("use math;\nin = given (n: Int, x: Num, v: (Num, Num));\nprovide {term}");
        let outcome = checked(&file(&source));
        (print_type(&outcome.value), kinds(&outcome))
    };
    let cases = [
        ("in.n + 1", "Int"),
        ("in.n / 2", "Num"),
        ("in.x + 1", "Num"),
        ("in.v * 2", "Num, Num"),
        ("in.v + in.v", "Num, Num"),
        ("math.floor in.x", "Int"),
        ("math.length in.v", "Num"),
        ("math.sin in.n", "Num"),
    ];
    for (term, type_text) in cases {
        assert_eq!(typed(term), (type_text.to_owned(), vec![]), "{term}");
    }
    assert_eq!(typed("in.v + (1, 2, 3)").1, [FindingKind::ArgumentDropped]);
}

proptest! {
    /// The type a check gives holds the value of the run [28.3], here for whole numbers.
    #[test]
    fn whole_numbers_stay_whole_under_add_sub_mul(a in -50i32..50, b in -50i32..50) {
        for sign in ["+", "-", "*"] {
            let source = format!("({a}) {sign} ({b})");
            let (value, found) = value_of(&source);
            prop_assert_eq!(found, vec![]);
            let fits = format!("({value}) :: Int");
            prop_assert_eq!(value_of(&fits), (value, vec![]));
        }
    }
}
