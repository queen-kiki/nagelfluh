//! The surface syntax (SPEC, "How a term is written"): source texts, the values and types they
//! print as and the findings they give, for every former and every boundary of binding; that
//! what is printed reads back; and the example file.

use nagelfluh::{
    host::Host,
    parse::{
        Supply, SyntaxError, Warning, core_environment, evaluate_seen, format_term,
        parse_file_recovering, parse_term, warnings,
    },
};
use nagelfluh_core::findings::FindingKind;

mod support;

use support::{file, kinds, ran, type_of, value_of};

/// A source, the value it prints as, and the type the check gives it; neither has a finding.
const CLEAN: &[(&str, &str, &str)] = &[
    ("()", "()", "()"),
    ("#a", "#a", "#a@1"),
    ("#a@2", "#a@2", "#a@3"),
    ("#a@-1", "#a@-1", "#a"),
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
    ("lift (#a | #b)", "#a@1 | #b@1", "#a@2 | #b@2"),
    ("lift #a | lift #b@1", "#a@1 | #b@2", "#a@2 | #b@3"),
    ("Atom@2", "Atom@2", "Atom@3"),
    ("Univ@1", "Univ@1", "Univ@2"),
    ("Atom", "Atom", "Atom"),
    ("Atom@1", "Atom@1", "Atom@2"),
    ("Atom*", "Atom*", "Atom*"),
    ("Atom*", "Atom*", "Atom*"),
    ("(#a | #b)*", "(#a | #b)*", "(#a@1 | #b@1)*"),
    (
        "s: (s: (z: ())) :: NatTree",
        "s: (s: (z: ()))",
        "s: (s: (z: ()))",
    ),
    ("let x = #a; (x, #b)", "#a, #b", "#a@1, #b@1"),
    (
        "((x :: lift (#a | #b)) => (x, x)) #b",
        "#b, #b",
        "#b@1, #b@1",
    ),
    ("(x => x) #a", "#a", "#a@1"),
    (
        "(x :: lift (#a | #b)) => (x, x)",
        "(x :: #a@1 | #b@1) => (x, x)",
        "(#a@1 | #b@1) -> ((#a@1 | #b@1), (#a@1 | #b@1))",
    ),
    (
        "x => y => (x, y)",
        "x => y => (x, y)",
        "Atom* -> Atom* -> Atom*",
    ),
    (
        "(x :: lift #a | lift #b@1) => x",
        "(x :: #a@1 | #b@2) => x",
        "(#a@1 | #b@2) -> (#a@1 | #b@2)",
    ),
    ("Atom@1 -> Atom@1", "Atom@1 -> Atom@1", "Atom@2 -> Atom@2"),
    (
        "((x :: lift (#a | #b)) => (y :: lift (#a | #b)) => (x, y)) #a",
        "(y :: #a@1 | #b@1) => (#a, y)",
        "(#a@1 | #b@1) -> (#a@1, (#a@1 | #b@1))",
    ),
    (
        "((f :: Atom@1 -> Atom@1) => f #c) ((x :: Atom@1) => x)",
        "#c",
        "#c@1",
    ),
    (
        "let f = (x :: Atom*) => (x, x); f (f #a)",
        "#a, #a, #a, #a",
        "#a@1, #a@1, #a@1, #a@1",
    ),
    ("#a :: Atom@1", "#a", "#a@1"),
    ("(#a, #b) :: (lift (#a | #b), Atom)", "#a, #b", "#a@1, #b@1"),
];

/// A source, the value it prints as, and the kinds of its findings: the same in a run and in
/// a check.
const DROPPING: &[(&str, &str, &[FindingKind])] = &[
    ("!", "!", &[FindingKind::Nothing]),
    ("#a :: lift #b", "!", &[FindingKind::DoesNotFit]),
    (
        "((x :: lift #b) => x) #a",
        "!",
        &[FindingKind::ArgumentDropped],
    ),
    (
        "((x :: lift #a) => x) (#a | #b)",
        "#a",
        &[FindingKind::ArgumentDropped],
    ),
    (
        "((x :: Atom@1) => x) ((y :: Atom@1) => y)",
        "!",
        &[FindingKind::ArgumentDropped],
    ),
    (
        "((x :: lift #a) => (y :: lift #a) => x) #a #b",
        "!",
        &[FindingKind::ArgumentDropped],
    ),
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
        ("l: Atom@1 -> Atom@1", "l: (Atom@1 -> Atom@1)"),
        ("lower Atom@1 & #a", "(lower Atom@1) & #a"),
        ("#a* , #b", "(#a*), #b"),
        (
            "μ T. leaf: Atom@1 | node: (T, T)",
            "mu T. ((leaf: Atom@1) | (node: (T, T)))",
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
    assert_eq!(value_of("lower Atom@1 & (#a | ())"), ("#a".into(), vec![]));
    let claimed = value_of("(#a | ()) :: Atom@1");
    assert_eq!(claimed, ("#a".into(), vec![FindingKind::DoesNotFit]));
}

#[test]
fn alternatives_of_functions_take_what_any_of_them_takes() {
    let source = "(((x :: lift (#a | #b)) => #n) | ((x :: lift (#c | #d)) => #t)) (#a | #c)";
    assert_eq!(value_of(source), ("#n | #t".into(), vec![]));
    assert_eq!(type_of(source), ("#n@1 | #t@1".into(), vec![]));
}

/// Each part of a tuple is given the whole argument, and a constant, data or a box, gives
/// itself: a file's root, definitions before a function, applies so.
#[test]
fn a_tuple_applied_gives_each_part_the_argument() {
    let pair = "(((x :: Atom@1) => (x, x)), ((y :: Atom@1) => {y})) #a";
    assert_eq!(value_of(pair), ("#a, #a, {#a}".into(), vec![]));
    let root = "(t: Atom@1, ((x :: Atom@1) => (a: x))) #a";
    assert_eq!(value_of(root), ("t: Atom@1, a: #a".into(), vec![]));
    let labelled = "(f: ((x :: Atom@1) => x), ((x :: Atom@1) => (a: x))) #a";
    assert_eq!(value_of(labelled).1, vec![]);
    let constant = vec![FindingKind::AppliesConstant];
    assert_eq!(
        value_of("(#a | #b) #c"),
        ("#a | #b".into(), constant.clone())
    );
    assert_eq!(type_of("(#a | #b) #c").1, constant);
    assert_eq!(value_of("#a !").1, vec![FindingKind::Nothing]);
}

/// A record is strict: with a part that is nothing it is nothing [22.11], also where it is
/// fitted, and nothing is failure. A function that cannot take a record is not reached by
/// it, so what two alternative functions give is the other's result alone, and a wrong
/// argument to that is found.
#[test]
fn a_record_with_a_part_that_is_nothing_is_nothing() {
    let nothing = vec![FindingKind::Nothing];
    for source in ["{!}", "l: !", "(a: !, f: (x => x))", "{!, #a}"] {
        assert_eq!(value_of(source), ("!".into(), nothing.clone()), "{source}");
    }
    let both = "let N = lift (#a | #b); let T = lift (#s | #t); \
        let h = (n :: N) => #b; \
        let f1 = (p :: (a: N, g: N -> N)) => (x :: N) => (p.g x, x); \
        let f2 = (p :: (a: T, g: N -> N)) => (x :: T) => (p.a, x); \
        let both = (f1 | f2) (a: #a, g: h);";
    assert_eq!(
        value_of(&format!("{both} both #a")),
        ("#b, #a".into(), vec![])
    );
    let dropped = vec![FindingKind::ArgumentDropped];
    assert_eq!(
        value_of(&format!("{both} both #t")),
        ("!".into(), dropped.clone())
    );
    assert_eq!(type_of(&format!("{both} both #t")).1, dropped);
}

/// A function type is a test, settled where a function is given it. One that takes less than
/// the type takes does not have the type: that is found where it is given, not where it is
/// later called. The function stays what it is.
#[test]
fn a_function_that_takes_less_than_its_type_asks_does_not_fit() {
    let dropped = vec![FindingKind::ArgumentDropped];
    let types = "let N = lift (#a | #b); let I = lift #a;";
    let narrow = format!("{types} ((g :: N -> N) => g) ((x :: I) => x)");
    let as_it_is = "(x :: #a@1) => x";
    assert_eq!(value_of(&narrow), (as_it_is.into(), dropped.clone()));
    assert_eq!(type_of(&narrow).1, dropped);
    let wide = format!("{types} ((g :: I -> I) => g #a) ((x :: N) => x)");
    assert_eq!(value_of(&wide), ("#a".into(), vec![]));
    assert_eq!(type_of(&wide).1, vec![]);
    let not_every = format!("{types} ((h :: Atom* -> Atom*) => h #a) ((x :: N) => x)");
    assert_eq!(value_of(&not_every), ("#a".into(), dropped));
    let generic = "let twice = (S :: Atom*) => (f :: S -> S) => (z :: S) => f (f z); \
        twice (lift (#a | #b)) (((x :: lift #a) => #b) | ((x :: lift #b) => #a)) #a";
    assert_eq!(value_of(generic), ("#a".into(), vec![]));
    assert_eq!(type_of(generic).1, vec![]);
}

/// A function whose result is not of the type its function type gives does not fit either,
/// and that too is found where it is given, before it is called [25.11].
#[test]
fn a_result_of_the_wrong_type_is_found_where_the_function_is_given() {
    let dropped = vec![FindingKind::ArgumentDropped];
    let types = "let N = lift (#a | #b);";
    let never_called = format!("{types} ((g :: N -> N) => #z) ((x :: N) => #c)");
    assert_eq!(value_of(&never_called), ("#z".into(), dropped.clone()));
    assert_eq!(type_of(&never_called).1, dropped);
    let ascribed = format!("{types} ((x :: N) => #c) :: N -> N");
    assert_eq!(value_of(&ascribed).1, vec![FindingKind::DoesNotFit]);
    let fine = format!("{types} ((g :: N -> N) => #z) ((x :: N) => #a)");
    assert_eq!(value_of(&fine), ("#z".into(), vec![]));
}

/// A domain that holds functions is settled where the function is given too: a function that
/// calls its parameter with any name of a set is not one for functions on a smaller set only.
#[test]
fn a_domain_that_holds_functions_is_settled_where_the_function_is_given() {
    let dropped = vec![FindingKind::ArgumentDropped];
    let types = "let N = lift (#a | #b); let I = lift #a; let T = lift #t;";
    let asks_more = format!("{types} ((k :: (I -> N) -> N) => #a) ((h :: N -> N) => h #b)");
    assert_eq!(value_of(&asks_more), ("#a".into(), dropped.clone()));
    assert_eq!(type_of(&asks_more).1, dropped);
    let asks_less = format!("{types} ((k :: (N -> N) -> N) => #a) ((h :: I -> N) => h #a)");
    assert_eq!(value_of(&asks_less), ("#a".into(), vec![]));
    assert_eq!(type_of(&asks_less).1, vec![]);
    let wrong_result = format!("{types} ((k :: (N -> N) -> N) => #a) ((h :: N -> T) => #a)");
    assert_eq!(value_of(&wrong_result).1, dropped);
}

/// A function met with a function type with which it shares no argument is nothing, so
/// alternatives that take functions of different types each get their own. Written out, that
/// nothing is failure.
#[test]
fn a_function_that_shares_nothing_with_a_function_type_is_nothing() {
    let types = "let I = lift #a; let T = lift #t;";
    let disjoint = format!("{types} ((x :: I) => x) & lower (T -> T)");
    assert_eq!(
        value_of(&disjoint),
        ("!".into(), vec![FindingKind::Nothing])
    );
    let either = format!("{types} (((f :: I -> I) => #i) | ((f :: T -> T) => #t)) ((x :: I) => x)");
    assert_eq!(value_of(&either), ("#i".into(), vec![]));
}

/// The type of a result may depend on the argument. It is then not known where a function is
/// fitted, and the result is settled at each call [25.11].
#[test]
fn a_result_type_that_depends_on_the_argument_is_settled_at_the_call() {
    let same = "let N = lift (#a | #b); let same = (g :: (x :: N) -> x) => g;";
    let kept = format!("{same} same ((x :: N) => x) #b");
    assert_eq!(value_of(&kept), ("#b".into(), vec![]));
    let other = format!("{same} same ((x :: N) => #a) #b");
    assert_eq!(
        value_of(&other),
        ("!".into(), vec![FindingKind::ResultDropped])
    );
    let unused = format!("{same} same ((x :: N) => #a)");
    assert_eq!(value_of(&unused).1, vec![]);
}

/// Alternatives of functions are one function: they fit a function type when together they
/// take all it takes, and what one of them does not take is not dropped.
#[test]
fn alternatives_of_functions_fit_a_function_type_together() {
    let either = "let N = lift (#a | #b); let T = lift (#c | #d); \
        let either = ((x :: N) => #n) | ((x :: T) => #t);";
    let both = format!("{either} ((h :: (N | T) -> Atom*) => h (#a | #c)) either");
    assert_eq!(value_of(&both), ("#n | #t".into(), vec![]));
    assert_eq!(type_of(&both).1, vec![]);
    let one = format!("{either} ((h :: (N | T) -> Atom*) => h #a) either");
    assert_eq!(value_of(&one), ("#n".into(), vec![]));
    let more = format!("{either} ((h :: (N | T | #x@1) -> Atom*) => h #a) either");
    assert_eq!(value_of(&more).1, vec![FindingKind::ArgumentDropped]);
}

#[test]
fn a_recursive_type_holds_the_values_of_every_depth() {
    let tree = "(μ T. leaf: lift (#a | #b | #c) | node: (T, T))";
    let fits = format!("(node: (leaf: #a, node: (leaf: #b, leaf: #c))) :: {tree}");
    assert_eq!(
        value_of(&fits),
        (
            "node: (leaf: #a, node: (leaf: #b, leaf: #c))".into(),
            vec![]
        )
    );
    let wrong = format!("(node: (leaf: #a, leaf: #x)) :: {tree}");
    assert_eq!(
        value_of(&wrong),
        ("!".into(), vec![FindingKind::DoesNotFit])
    );
}

/// `fold f a` gives every box of `a`, innermost first and label included, to `f` [15.1].
#[test]
fn fold_replaces_every_box_innermost_first() {
    assert_eq!(
        value_of("fold ((b :: Atom*) => unbox b) {#a, {#b}}"),
        ("#a, #b".into(), vec![])
    );
    let leaves = "fold (((n :: (leaf: Atom@1)) => n.leaf) | ((n :: (node: Atom*)) => n.node)) \
        (node: (leaf: #e, node: (leaf: #f, leaf: #g)))";
    assert_eq!(value_of(leaves), ("#e, #f, #g".into(), vec![]));
    assert_eq!(type_of(leaves).1, vec![]);
}

/// A name is the set of all its definitions in scope; none hides another, a parameter
/// included, and a definition repeated changes nothing [2.6].
#[test]
fn a_name_is_all_its_definitions_in_scope() {
    assert_eq!(
        value_of("let x = #a; let x = #b; x"),
        ("#a | #b".into(), vec![])
    );
    assert_eq!(value_of("let x = #a; let x = #a; x"), ("#a".into(), vec![]));
    assert_eq!(
        value_of("let x = #a; ((x :: Atom@1) => x) #b"),
        ("#a | #b".into(), vec![])
    );
    let overloaded = "let f = (x :: lift (#a | #b)) => #n; let f = (x :: lift (#c | #d)) => #t;";
    assert_eq!(
        value_of(&format!("{overloaded} f #c")),
        ("#t".into(), vec![])
    );
    assert_eq!(
        value_of(&format!("{overloaded} f #a")),
        ("#n".into(), vec![])
    );
    assert_eq!(type_of(&format!("{overloaded} f (#a | #c)")).1, vec![]);
}

/// Types of names for the files of the tests: `I` within `N`, and `O` apart from both. None
/// is called `T`, which the recursive types here bind, and would join.
const TYPES: &str = "def N :: Univ@1 = lift (#a | #b);\n\
    def I :: Univ@1 = lift #a;\n\
    def O :: Univ@1 = lift (#c | #d);\n";

/// The warnings of the file `source`, without the standard library, in words.
fn warned(source: &str) -> Vec<String> {
    let parsed = file(&format!("#![no_std]\n{TYPES}{source}"));
    let (_, seen) = evaluate_seen(&parsed, Supply::Types).unwrap();
    warnings(&parsed, &seen)
        .iter()
        .map(Warning::message)
        .collect()
}

/// A definition joining others is warned about when the join may not be what is meant:
/// functions whose argument types are the same or overlap, along the whole curried chain; a
/// constant; and a definition the others already hold.
#[test]
fn joins_that_may_not_be_meant_are_warned_about() {
    let same = "multiple definitions with the same argument type";
    let overlapping = "multiple definitions with overlapping argument types";
    let cases: [(&str, &[&str]); 6] = [
        (
            "def f :: N -> Atom* = (x :: N) => #n;\n\
             def f :: O -> Atom* = (x :: O) => #t;",
            &[],
        ),
        (
            "def g :: N -> Atom* = (x :: N) => #a;\n\
             def g :: N -> Atom* = (x :: N) => #b;",
            &[same],
        ),
        (
            "def h :: N -> Atom* = (x :: N) => #a;\n\
             def h :: I -> Atom* = (x :: I) => #b;",
            &[overlapping],
        ),
        (
            "def k :: N -> N -> Atom* = (x :: N) => (y :: N) => #a;\n\
             def k :: N -> O -> Atom* = (x :: N) => (y :: O) => #b;",
            &[],
        ),
        (
            "def c :: Atom* = #a;\ndef c :: Atom* = #b;",
            &["multiple definitions of constant"],
        ),
        (
            "def d :: Atom* = #a | #b;\ndef d :: Atom* = #a;",
            &["additional declaration does nothing"],
        ),
    ];
    for (source, expected) in cases {
        assert_eq!(warned(source), expected, "{source}");
    }
}

/// `use e.*` brings in the labels every value of `e` has, and says which it leaves out.
#[test]
fn use_of_a_record_says_what_it_leaves_out() {
    let source = "def r :: Atom* = (a: #a) | (a: #b, b: #c);\nuse r.*;\ndef main :: Atom* = a;";
    assert_eq!(warned(source), ["use leaves out b"]);
    let main = ran(&file(&format!("#![no_std]\n{source}")));
    assert_eq!(nagelfluh::parse::print(&main.value), "#a | #b");
}

#[test]
fn a_former_without_its_operands_does_not_parse() {
    for source in ["unbox", "fold", "fold (x => x)"] {
        let errors = parse_term(source, &core_environment()).unwrap_err();
        assert!(
            matches!(errors.as_slice(), [SyntaxError::Unexpected { .. }]),
            "{source}: {errors:?}"
        );
    }
}

/// `Univ` is the type of the values on a level, and is written with it.
#[test]
fn a_universe_without_its_level_does_not_parse() {
    for source in ["Univ", "Univ 1"] {
        assert!(parse_term(source, &core_environment()).is_err(), "{source}");
    }
}

#[test]
fn a_keyword_is_never_a_name() {
    for source in [
        "let unbox = #a; unbox",
        "(Atom => Atom)",
        "let key = #a; key",
        "let Univ = #a; Univ",
    ] {
        assert!(parse_term(source, &core_environment()).is_err(), "{source}");
    }
}

/// Parentheses that turn out to hold a parameter are read once: before, each level of
/// parameters nested in a parameter's domain read the next three times.
#[test]
fn nested_parameters_are_read_once() {
    let domain = (0..64).fold("Atom".to_owned(), |inner, _| {
        format!("(x :: {inner}) -> Atom")
    });
    let source = format!("(f :: {domain}) => f");
    assert!(parse_term(&source, &core_environment()).is_ok());
}

#[test]
fn a_misplaced_statement_and_a_wrong_qualifier_are_named() {
    let cases = [
        ("private given x :: Atom*;", "given cannot be private"),
        ("native def a :: Atom* = #a;", "a native def has no value"),
        ("def a :: Atom*;", "only a native def has no value"),
        (
            "def r :: Atom* = (b: #b);\nprivate use r.b;",
            "use cannot be private",
        ),
        ("private private def a :: Atom* = #a;", "private twice"),
        ("let a = #a;", "let is only in a term"),
        (
            "def a :: Atom* = let b = #a; def c :: Atom* = b; c;",
            "def is only at the top of a file",
        ),
        (
            "def a :: Atom* = private let b = #a; b;",
            "private is only at the top of a file",
        ),
        (
            "def a :: Atom* = (x) => x;",
            "a parameter is written (x :: T)",
        ),
    ];
    for (source, message) in cases {
        assert_eq!(syntax_errors(source), [message], "{source}");
    }
}

#[test]
fn what_was_expected_is_said_shortly() {
    let cases = [
        (
            "def a :: Atom* = #a\ndef b :: Atom* = #b;",
            "found 'def', expected ';'",
        ),
        ("def a :: Atom* = (#a, #b;", "found ';', expected ')'"),
        ("def a :: Atom* = \"x\";", "found '\"', expected term"),
        ("def a :: ;", "found ';', expected type"),
    ];
    for (source, message) in cases {
        assert_eq!(syntax_errors(source), [message], "{source}");
    }
}

/// Where a closing bracket is expected, the error points at the bracket left open: the one
/// whose closing bracket, by its indentation, is meant for a bracket around it; else the
/// innermost one still open.
#[test]
fn an_error_points_at_the_bracket_left_open() {
    let open_at = |source: &str| {
        let host = Host::new();
        let (_, errors) = parse_file_recovering(source, &core_environment(), &host);
        match errors.as_slice() {
            [
                SyntaxError::Unexpected {
                    open: Some(open), ..
                },
            ] => {
                let line = source[..open.span.start].matches('\n').count() + 1;
                Some((line, open.by_indentation))
            }
            _ => None,
        }
    };
    let inner_forgotten = "def d :: Atom* = (\n    a: #a,\n    b: (#b, #c,\n    c: #d\n);";
    assert_eq!(open_at(inner_forgotten), Some((3, true)));
    let outer_forgotten = "def d :: Atom* = (\n    a: #a,\n    b: (#b, #c),\n    c: #d\n;";
    assert_eq!(open_at(outer_forgotten), Some((1, false)));
    assert_eq!(open_at("def a :: Atom* = (#a, #b;"), Some((1, false)));
    assert_eq!(open_at("def a :: Atom* = #a\ndef b :: Atom* = #b;"), None);
}

/// An item that does not parse is skipped to the next item, past the statements of a term.
#[test]
fn an_item_that_does_not_parse_is_skipped_to_the_next() {
    let source = "def a :: Atom* = let b = #a; (b;\ndef c :: Atom* = #c;";
    assert_eq!(syntax_errors(source), ["found ';', expected ')'"]);
}

/// The messages of the syntax errors of the file `source`.
fn syntax_errors(source: &str) -> Vec<String> {
    let host = Host::new();
    let (_, errors) = parse_file_recovering(source, &core_environment(), &host);
    errors.iter().map(ToString::to_string).collect()
}

#[test]
fn an_atom_may_be_written_with_a_keyword() {
    assert_eq!(
        value_of("#fold, #Univ, #mu, #μ"),
        ("#fold, #Univ, #mu, #μ".into(), vec![])
    );
}

#[test]
fn a_universe_holds_the_types_of_its_level() {
    assert_eq!(
        value_of("(lift (#a | #b) :: Univ@1)"),
        ("#a@1 | #b@1".into(), vec![])
    );
    assert_eq!(
        value_of("((lift #a, lift #b) :: Univ@1)"),
        ("#a@1, #b@1".into(), vec![])
    );
    assert_eq!(value_of("(Univ@1 :: Univ@2)").1, vec![]);
    assert_eq!(
        value_of("(#a :: Univ@1)"),
        ("!".into(), vec![FindingKind::DoesNotFit])
    );
}

/// What a value prints as is a term with that value.
#[test]
fn what_is_printed_reads_back() {
    let sources = CLEAN.iter().map(|(source, _, _)| *source);
    for source in sources.chain(["μ T. leaf: lift (#a | #b) | node: (T, T)", "NatTree"]) {
        let (printed, _) = value_of(source);
        assert_eq!(value_of(&printed).0, printed, "{source}");
    }
}

#[test]
fn a_term_is_formatted_with_the_parentheses_it_needs() {
    let formatted = |source: &str| format_term(source, 100).unwrap();
    assert_eq!(formatted("((#a,#b)&(#c))|#d"), "(#a, #b) & #c | #d");
    assert_eq!(formatted("lower   (Atom@1)&#a"), "lower Atom@1 & #a");
    assert_eq!(
        formatted("mu T.leaf:Atom@1|node:(T,T)"),
        "μ T. leaf: Atom@1 | node: (T, T)"
    );
    assert_eq!(formatted("#x@-1"), "#x@-1");
}

/// A function reaches as far as the codomain of `->`: over `l:` and `->`, not over `,`, `&` or
/// `|`. A sum of functions and a record of them need no brackets.
#[test]
fn a_function_reaches_as_far_as_an_arrow() {
    let same = [
        (
            "((x :: #a@1) => #b) | ((y :: #b@1) => #c)",
            "(x :: #a@1) => #b | (y :: #b@1) => #c",
        ),
        (
            "(l: (x => x), m: (y => #b)).m #a",
            "(l: x => x, m: y => #b).m #a",
        ),
        ("(x => (l: x)) #a", "(x => l: x) #a"),
        ("(x => (let y = x; y)) #a", "(x => let y = x; y) #a"),
    ];
    for (bracketed, bare) in same {
        assert_eq!(value_of(bare), value_of(bracketed), "{bare}");
    }
    let formatted = |source: &str| format_term(source, 100).unwrap();
    assert_eq!(formatted("Atom -> l: Atom"), "Atom -> l: Atom");
    assert_eq!(formatted("x => (x, x)"), "x => (x, x)");
    assert_eq!(formatted("((x => x), #a)"), "(x => x, #a)");
    assert_eq!(formatted("(x => x) #a"), "(x => x) #a");
}

/// A label is data, so any word is one, a keyword too.
#[test]
fn a_label_may_be_a_keyword() {
    assert_eq!(value_of("(key: #a, fold: #b).fold"), ("#b".into(), vec![]));
}

#[test]
fn a_tuple_and_a_box_may_end_with_a_comma() {
    assert_eq!(value_of("(#a, #b,)"), value_of("(#a, #b)"));
    assert_eq!(value_of("{#a, #b,}"), value_of("{#a, #b}"));
}

/// `*` binds as `.l` does, tighter than anything else; `lift`, `lower` and `unbox` each take
/// one operand, as `fold` takes two, so a word in front of a term applies as a function does.
#[test]
fn a_star_binds_tightest_and_a_former_takes_its_operands() {
    let formatted = |source: &str| format_term(source, 100).unwrap();
    assert_eq!(formatted("lower (#a@1*)"), "lower #a@1*");
    assert_eq!(formatted("f (#a*)"), "f #a*");
    assert_eq!(formatted("(f #a)*"), "(f #a)*");
    assert_eq!(formatted("(lift f) #a"), "lift f #a");
    assert_eq!(formatted("lift (f #a)"), "lift (f #a)");
    assert_eq!(formatted("(unbox f) #a"), "unbox f #a");
    assert_eq!(formatted("lift (lower #a)"), "lift (lower #a)");
    assert_eq!(value_of("lower #a@1* & #a"), ("#a".into(), vec![]));
}

#[test]
fn the_example_runs_and_checks() {
    let source = include_str!("../examples/hello_world.nf");
    let parsed = file(source);
    let outcome = ran(&parsed);
    assert_eq!(kinds(&outcome), []);
    assert_eq!(kinds(&support::checked(&parsed)), []);
}

/// In a check an input is something of its type. Where the check cannot show a value to be
/// something, that is a type error: `!` is failure.
#[test]
fn a_value_that_may_be_nothing_is_a_type_error() {
    let typed = |term: &str| {
        let source = format!("{TYPES}given in :: (x: N);\ndef main :: Atom* = {term};");
        let mut found = kinds(&support::checked(&file(&source)));
        // The type of `main` asks again whether its value is something.
        found.dedup();
        found
    };
    assert_eq!(typed("in.x"), []);
    assert_eq!(typed("((y :: N) => (y, y)) in.x"), []);
    // What a name of `N` shares with the names of `I` may be nothing.
    assert_eq!(typed("in.x & lower I"), [FindingKind::Nothing]);
    assert_eq!(
        typed("((y :: N) => (y, y)) (in.x & lower I)"),
        [FindingKind::Nothing]
    );
    // A function that does not take every name of `N` is not given one.
    let dropped = typed("((y :: I) => y) in.x");
    assert_eq!(dropped.first(), Some(&FindingKind::ArgumentDropped));
}

/// Alternatives of functions that together take an argument give, for one that is not known,
/// the join of what each gives.
#[test]
fn alternatives_that_take_an_argument_together_give_something() {
    let source = format!(
        "{TYPES}given in :: (s: (circle: N | square: N));\n\
        def main :: Atom* = (((c :: (circle: N)) => {{c.circle}}) \
        | ((q :: (square: N)) => {{q.square}})) in.s;"
    );
    let outcome = support::checked(&file(&source));
    assert_eq!(
        (
            nagelfluh::parse::print_type(&outcome.value),
            kinds(&outcome)
        ),
        ("{#a@1 | #b@1}".into(), vec![])
    );
}

/// A fold has the type its function gives: one pass, with every box inside a box taken as what
/// the function gives on all it takes [16.5]. Where the function may give nothing, that is a
/// type error.
#[test]
fn a_fold_has_the_type_its_function_gives() {
    let typed = |handlers: &str| {
        let source = format!(
            "{TYPES}given in :: (tree: μ T. leaf: N | node: (T, T));\n\
             def main :: Atom* = fold ({handlers}) in.tree;"
        );
        let outcome = support::checked(&file(&source));
        (
            nagelfluh::parse::print_type(&outcome.value),
            kinds(&outcome),
        )
    };
    let node = "((n :: (node: (N, N))) => n.node.0)";
    // A box inside a box is taken as all the function gives, `#a` or the names of `N`.
    let first = format!("((n :: (leaf: N)) => #a) | {node}");
    assert_eq!(typed(&first), ("#a@1 | #b@1".into(), vec![]));
    let leftmost = format!("((n :: (leaf: N)) => n.leaf) | {node}");
    assert_eq!(typed(&leftmost), ("#a@1 | #b@1".into(), vec![]));
    let narrower = format!("((n :: (leaf: N)) => (n.leaf & lower I)) | {node}");
    assert!(typed(&narrower).1.contains(&FindingKind::Nothing));
}

/// A fold that builds a longer tuple with every layer has a type too: the function says what
/// is under a layer.
#[test]
fn a_fold_that_builds_a_tuple_has_a_type() {
    let typed = |of_layer: &str| {
        let source = format!(
            "{TYPES}given in :: (drink: (μ L. glass: () | layer: (N, L)));\n\
             def main :: Atom* = fold (((g :: (glass: ())) => ()) | ({of_layer})) in.drink;"
        );
        kinds(&support::checked(&file(&source)))
    };
    assert_eq!(typed("(l :: (layer: (N, N*))) => l.layer"), []);
    assert_eq!(typed("(l :: (layer: Atom*)) => l.layer"), []);
    // A function that takes less under a layer than is there is not given it.
    assert!(typed("(l :: (layer: (N, N))) => l.layer").contains(&FindingKind::ArgumentDropped));
}
