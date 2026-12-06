//! The surface syntax (SPEC, "How a term is written"): source texts, the values and types they
//! print as and the findings they give, for every former and every boundary of binding; that
//! what is printed reads back; and the example file.

use nagelfluh::parse::{SyntaxError, core_environment, format_term, parse_term};
use nagelfluh_core::findings::FindingKind;

mod support;

use support::{file, kinds, ran, type_of, value_of};

/// A source, the value it prints as, and the type the check gives it; neither has a finding.
const CLEAN: &[(&str, &str, &str)] = &[
    ("!", "!", "!"),
    ("()", "()", "()"),
    ("#a", "#a", "#a@1"),
    ("#a@2", "#a@2", "#a@3"),
    ("#a@-1", "#a@-1", "#a"),
    ("1.5", "1.5", "Num"),
    ("\"hi\"", "\"hi\"", "Text"),
    ("#a | #b", "#a | #b", "#a@1 | #b@1"),
    ("#a, #b", "#a, #b", "#a@1, #b@1"),
    ("{#a}", "{#a}", "{#a@1}"),
    ("{}", "{}", "{}"),
    ("l: #a", "l: #a", "l: #a@1"),
    ("(l: #a, m: #b).m", "#b", "#b@1"),
    ("(#a, #b).1", "#b", "#b@1"),
    ("unbox {#a, #b}", "#a, #b", "#a@1, #b@1"),
    ("lift #a", "#a@1", "#a@2"),
    ("lower #a@1", "#a", "#a@1"),
    ("lower (lift #a)", "#a", "#a@1"),
    ("Num", "Num", "Num@2"),
    ("Num@2", "Num@2", "Num@3"),
    ("Int", "Int", "Int@2"),
    ("Num | Text", "Num | Text", "Num@2 | Text@2"),
    ("Atom", "Atom", "Atom"),
    ("Atom@1", "Atom@1", "Atom@2"),
    ("Any", "Any", "Any"),
    ("Atom*", "Any", "Any"),
    ("(#a | #b)*", "(#a | #b)*", "(#a@1 | #b@1)*"),
    ("nat 2", "s: (s: (z: ()))", "s: (s: (z: ()))"),
    ("x = 1; x + 2", "3", "Num"),
    ("((x :: Num) => x * 2) 4", "8", "Num"),
    ("(x => x) #a", "#a", "#a@1"),
    ("(x :: Num) => x * 2", "(x :: Num) => x * 2", "Num -> Num"),
    ("x => y => (x, y)", "x => y => x, y", "Any -> Any -> Any"),
    (
        "(x :: Num | Text) => x",
        "(x :: Num | Text) => x",
        "(Num | Text) -> (Num | Text)",
    ),
    ("Num -> Num", "Num -> Num", "Num@2 -> Num@2"),
    (
        "((x :: Num) => (y :: Num) => x + y) 1",
        "(y :: Num) => 1 + y",
        "Num -> Num",
    ),
    (
        "((f :: Num -> Num) => f 3) ((x :: Num) => x + 1)",
        "4",
        "Num",
    ),
    ("f = (x :: Num) => x + 1; f (f 1)", "3", "Num"),
    ("1 :: Num", "1", "Num"),
    ("(1, #a) :: (Num, Atom)", "1, #a", "Num, #a@1"),
];

/// A source, the value it prints as, and the kinds of its findings: the same in a run and in
/// a check.
const DROPPING: &[(&str, &str, &[FindingKind])] = &[
    ("1 :: Text", "!", &[FindingKind::DoesNotFit]),
    ("((x :: Text) => x) 1", "!", &[FindingKind::ArgumentDropped]),
    (
        "((x :: Num) => x) (1 | \"a\")",
        "1",
        &[FindingKind::ArgumentDropped],
    ),
    (
        "((x :: Num) => x) ((y :: Num) => y)",
        "!",
        &[FindingKind::ArgumentDropped],
    ),
    ("1 + \"a\"", "!", &[FindingKind::ArgumentDropped]),
    ("(#a | #b) #c", "!", &[FindingKind::NotAFunction]),
    ("(#a).l", "!", &[FindingKind::NoSuchBox]),
    ("(#a).3", "!", &[FindingKind::PastTheEnd]),
];

#[test]
fn each_former_has_its_value_and_its_type() {
    for (source, value, type_text) in CLEAN {
        assert_eq!(value_of(source), ((*value).to_owned(), vec![]), "{source}");
        assert_eq!(
            type_of(source),
            ((*type_text).to_owned(), vec![]),
            "{source}"
        );
    }
}

#[test]
fn what_does_not_fit_is_dropped_and_found_in_the_run_and_in_the_check() {
    for (source, value, found) in DROPPING {
        assert_eq!(
            value_of(source),
            ((*value).to_owned(), found.to_vec()),
            "{source}"
        );
        assert_eq!(type_of(source).1, found.to_vec(), "{source}");
    }
}

/// `::`, `|`, `&`, `,`, `l:`, `->`, application and `.` bind in this order, loosest first.
#[test]
fn the_formers_bind_as_the_spec_says() {
    let same = [
        ("#a, #b & #a, #b | #c", "((#a, #b) & (#a, #b)) | #c"),
        ("#a | #b & #b", "#a | (#b & #b)"),
        ("#a | #b :: lift (#a | #b)", "(#a | #b) :: lift (#a | #b)"),
        ("l: #a, #b", "(l: #a), #b"),
        ("l: Num -> Num", "l: (Num -> Num)"),
        ("-1 + 2 * 3", "(-1) + (2 * 3)"),
        ("1 - 2 - 3", "(1 - 2) - 3"),
        ("lower Num & 1", "(lower Num) & 1"),
        ("#a* , #b", "(#a*), #b"),
        (
            "μ T. leaf: Num | node: (T, T)",
            "mu T. ((leaf: Num) | (node: (T, T)))",
        ),
    ];
    for (bare, bracketed) in same {
        assert_eq!(value_of(bare), value_of(bracketed), "{bare}");
    }
}

/// `&` asks what both hold and claims nothing; `::` claims the value has the type [25.4].
#[test]
fn a_meet_asks_and_an_ascription_claims() {
    assert_eq!(value_of("(#a | #b) & (#b | #c)"), ("#b".into(), vec![]));
    assert_eq!(value_of("lower Num & (1 | #a)"), ("1".into(), vec![]));
    let claimed = value_of("(1 | #a) :: Num");
    assert_eq!(claimed, ("1".into(), vec![FindingKind::DoesNotFit]));
}

#[test]
fn alternatives_of_functions_take_what_any_of_them_takes() {
    let source = "(((x :: Num) => #n) | ((x :: Text) => #t)) (1 | \"a\")";
    assert_eq!(value_of(source), ("#n | #t".into(), vec![]));
    assert_eq!(type_of(source), ("#n@1 | #t@1".into(), vec![]));
}

/// A pair of functions is a record, not a function [12.8].
#[test]
fn a_pair_of_functions_is_not_a_function() {
    let (value, found) = value_of("(((x :: Num) => x), ((y :: Num) => y)) 1");
    assert_eq!(
        (value.as_str(), found),
        ("!", vec![FindingKind::NotAFunction])
    );
    let pairing = "((x :: Num) => (x + 1, x * 2)) 3";
    assert_eq!(value_of(pairing), ("4, 6".into(), vec![]));
}

/// A record is strict: with a part that is nothing it is nothing [22.11], also where it is
/// fitted. So a function that cannot take a record gives nothing for it, what two alternative
/// functions give is then the other's result alone, and a wrong argument to that is found.
#[test]
fn a_record_with_a_part_that_is_nothing_is_nothing() {
    for source in ["{!}", "l: !", "(a: !, f: (x => x))", "{!, 1}"] {
        assert_eq!(value_of(source), ("!".into(), vec![]), "{source}");
    }
    let both = "h = (n :: Num) => n + 1; \
        f1 = (p :: (a: Num, g: Num -> Num)) => (x :: Num) => (p.g x, x); \
        f2 = (p :: (a: Text, g: Num -> Num)) => (x :: Text) => (p.a, x); \
        both = (f1 | f2) (a: 1, g: h);";
    assert_eq!(value_of(&format!("{both} both 2")), ("3, 2".into(), vec![]));
    let dropped = vec![FindingKind::ArgumentDropped];
    assert_eq!(
        value_of(&format!("{both} both \"t\"")),
        ("!".into(), dropped.clone())
    );
    assert_eq!(type_of(&format!("{both} both \"t\"")).1, dropped);
}

#[test]
fn a_recursive_type_holds_the_values_of_every_depth() {
    let tree = "(μ T. leaf: Num | node: (T, T))";
    let fits = format!("(node: (leaf: 1, node: (leaf: 2, leaf: 3))) :: {tree}");
    assert_eq!(
        value_of(&fits),
        ("node: (leaf: 1, node: (leaf: 2, leaf: 3))".into(), vec![])
    );
    let wrong = format!("(node: (leaf: 1, leaf: #x)) :: {tree}");
    assert_eq!(
        value_of(&wrong),
        ("!".into(), vec![FindingKind::DoesNotFit])
    );
}

/// `fold f a` gives every box of `a`, innermost first and label included, to `f` [15.1].
#[test]
fn fold_replaces_every_box_innermost_first() {
    assert_eq!(
        value_of("fold ((b :: Any) => unbox b) {1, {2}}"),
        ("1, 2".into(), vec![])
    );
    let size = "fold (((n :: (leaf: Num)) => 1) \
        | ((n :: (node: (Num, Num))) => n.node.0 + n.node.1)) \
        (node: (leaf: 5, node: (leaf: 6, leaf: 7)))";
    assert_eq!(value_of(size), ("3".into(), vec![]));
    assert_eq!(type_of(size), ("Num".into(), vec![]));
}

#[test]
fn a_former_written_as_an_application_is_not_a_value() {
    for source in ["unbox", "fold", "fold (x => x)"] {
        let errors = parse_term(source, &core_environment()).unwrap_err();
        assert!(
            matches!(errors.as_slice(), [SyntaxError::FormerAlone { .. }]),
            "{source}: {errors:?}"
        );
    }
}

/// What a value prints as is a term with that value.
#[test]
fn what_is_printed_reads_back() {
    let sources = CLEAN.iter().map(|(source, _, _)| *source);
    for source in sources.chain(["μ T. leaf: Num | node: (T, T)", "NatTree"]) {
        let (printed, _) = value_of(source);
        assert_eq!(value_of(&printed).0, printed, "{source}");
    }
}

#[test]
fn a_term_is_formatted_with_the_parentheses_it_needs() {
    let formatted = |source: &str| format_term(source, 100).unwrap();
    assert_eq!(formatted("((#a,#b)&(#c))|#d"), "(#a, #b) & #c | #d");
    assert_eq!(formatted("lower   (Num)&1"), "lower Num & 1");
    assert_eq!(
        formatted("mu T.leaf:Num|node:(T,T)"),
        "μ T. leaf: Num | node: (T, T)"
    );
    assert_eq!(formatted("#x@-1"), "#x@-1");
}

#[test]
fn the_example_runs_and_checks() {
    let source = include_str!("../examples/hello_world.nf");
    let parsed = file(source);
    let outcome = ran(&parsed);
    assert_eq!(kinds(&outcome), []);
    assert_eq!(kinds(&support::checked(&parsed)), []);
}
