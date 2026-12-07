//! The surface syntax (SPEC, "How a term is written"): source texts, the values and types they
//! print as and the findings they give, for every former and every boundary of binding; that
//! what is printed reads back; and the example file.

use nagelfluh::parse::{SyntaxError, core_environment, format_term, parse_term};
use nagelfluh_core::findings::FindingKind;

mod support;

use support::{file, kinds, ran, type_of, value_of};

/// A source, the value it prints as, and the type the check gives it; neither has a finding.
const CLEAN: &[(&str, &str, &str)] = &[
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
    ("!", "!", &[FindingKind::Nothing]),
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
/// fitted, and nothing is failure. A function that cannot take a record is not reached by
/// it, so what two alternative functions give is the other's result alone, and a wrong
/// argument to that is found.
#[test]
fn a_record_with_a_part_that_is_nothing_is_nothing() {
    let nothing = vec![FindingKind::Nothing];
    for source in ["{!}", "l: !", "(a: !, f: (x => x))", "{!, 1}"] {
        assert_eq!(value_of(source), ("!".into(), nothing.clone()), "{source}");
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

/// A function type is a test, settled where a function is given it. One that takes less than
/// the type takes does not have the type: that is found where it is given, not where it is
/// later called. The function stays what it is.
#[test]
fn a_function_that_takes_less_than_its_type_asks_does_not_fit() {
    let dropped = vec![FindingKind::ArgumentDropped];
    let narrow = "((g :: Num -> Num) => g) ((x :: Int) => x)";
    let as_it_is = "(x :: Int) => x";
    assert_eq!(value_of(narrow), (as_it_is.into(), dropped.clone()));
    assert_eq!(type_of(narrow).1, dropped);
    let wide = "((g :: Int -> Int) => g 2) ((x :: Num) => x)";
    assert_eq!(value_of(wide), ("2".into(), vec![]));
    assert_eq!(type_of(wide).1, vec![]);
    let not_every = "((h :: Any -> Any) => h 1) ((x :: Num) => x)";
    assert_eq!(value_of(not_every), ("1".into(), dropped));
    let generic = "twice = (S :: Any) => (f :: S -> S) => (z :: S) => f (f z); \
        twice Num ((x :: Num) => x + 1) 1";
    assert_eq!(value_of(generic), ("3".into(), vec![]));
    assert_eq!(type_of(generic).1, vec![]);
}

/// A function whose result is not of the type its function type gives does not fit either,
/// and that too is found where it is given, before it is called [25.11].
#[test]
fn a_result_of_the_wrong_type_is_found_where_the_function_is_given() {
    let dropped = vec![FindingKind::ArgumentDropped];
    let never_called = "((g :: Num -> Num) => 0) ((x :: Num) => \"a\")";
    assert_eq!(value_of(never_called), ("0".into(), dropped.clone()));
    assert_eq!(type_of(never_called).1, dropped);
    let ascribed = "((x :: Num) => \"a\") :: Num -> Num";
    assert_eq!(value_of(ascribed).1, vec![FindingKind::DoesNotFit]);
    let fine = "((g :: Num -> Num) => 0) ((x :: Num) => x + 1)";
    assert_eq!(value_of(fine), ("0".into(), vec![]));
}

/// A domain that holds functions is settled where the function is given too: a function that
/// calls its parameter with any number is not one for functions on whole numbers only.
#[test]
fn a_domain_that_holds_functions_is_settled_where_the_function_is_given() {
    let dropped = vec![FindingKind::ArgumentDropped];
    let asks_more = "((k :: (Int -> Num) -> Num) => 0) ((h :: Num -> Num) => h 1.5)";
    assert_eq!(value_of(asks_more), ("0".into(), dropped.clone()));
    assert_eq!(type_of(asks_more).1, dropped);
    let asks_less = "((k :: (Num -> Num) -> Num) => 0) ((h :: Int -> Num) => h 1)";
    assert_eq!(value_of(asks_less), ("0".into(), vec![]));
    assert_eq!(type_of(asks_less).1, vec![]);
    let wrong_result = "((k :: (Num -> Num) -> Num) => 0) ((h :: Num -> Text) => 1)";
    assert_eq!(value_of(wrong_result).1, dropped);
}

/// A function met with a function type with which it shares no argument is nothing, so
/// alternatives that take functions of different types each get their own. Written out, that
/// nothing is failure.
#[test]
fn a_function_that_shares_nothing_with_a_function_type_is_nothing() {
    let disjoint = "((x :: Int) => x) & lower (Text -> Text)";
    assert_eq!(value_of(disjoint), ("!".into(), vec![FindingKind::Nothing]));
    let either = "(((f :: Int -> Int) => #i) | ((f :: Text -> Text) => #t)) ((x :: Int) => x)";
    assert_eq!(value_of(either), ("#i".into(), vec![]));
}

/// The type of a result may depend on the argument. It is then not known where a function is
/// fitted, and the result is settled at each call [25.11].
#[test]
fn a_result_type_that_depends_on_the_argument_is_settled_at_the_call() {
    let same = "same = (g :: (x :: Num) -> x) => g;";
    let kept = format!("{same} same ((x :: Num) => x) 3");
    assert_eq!(value_of(&kept), ("3".into(), vec![]));
    let other = format!("{same} same ((x :: Num) => x + 1) 3");
    assert_eq!(
        value_of(&other),
        ("!".into(), vec![FindingKind::ResultDropped])
    );
    let unused = format!("{same} same ((x :: Num) => x + 1)");
    assert_eq!(value_of(&unused).1, vec![]);
}

/// Alternatives of functions are one function: they fit a function type when together they
/// take all it takes, and what one of them does not take is not dropped.
#[test]
fn alternatives_of_functions_fit_a_function_type_together() {
    let either = "either = ((x :: Num) => #n) | ((x :: Text) => #t);";
    let both = format!("{either} ((h :: (Num | Text) -> Any) => h (1 | \"a\")) either");
    assert_eq!(value_of(&both), ("#n | #t".into(), vec![]));
    assert_eq!(type_of(&both).1, vec![]);
    let one = format!("{either} ((h :: (Num | Text) -> Any) => h 1) either");
    assert_eq!(value_of(&one), ("#n".into(), vec![]));
    let more = format!("{either} ((h :: (Num | Text | #x@1) -> Any) => h 1) either");
    assert_eq!(value_of(&more).1, vec![FindingKind::ArgumentDropped]);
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

/// In a check an input is something of its type. Where the check cannot show a value to be
/// something, that is a type error: `!` is failure.
#[test]
fn a_value_that_may_be_nothing_is_a_type_error() {
    let typed = |term: &str| {
        let source = format!("in = given (x: Num);\nprovide {term}");
        kinds(&support::checked(&file(&source)))
    };
    assert_eq!(typed("in.x"), []);
    assert_eq!(typed("in.x + 1"), []);
    assert_eq!(typed("((y :: Num) => (y, y)) in.x"), []);
    // What a number shares with the whole numbers may be nothing.
    assert_eq!(typed("in.x & lower Int"), [FindingKind::Nothing]);
    assert_eq!(
        typed("((y :: Num) => y + 1) (in.x & lower Int)"),
        [FindingKind::Nothing]
    );
    // A function that does not take every number is not given one.
    assert_eq!(
        typed("((y :: Int) => y) in.x"),
        [FindingKind::ArgumentDropped]
    );
}

/// Alternatives of functions that together take an argument give, for one that is not known,
/// the join of what each gives.
#[test]
fn alternatives_that_take_an_argument_together_give_something() {
    let source = "in = given (s: (circle: Num | square: Num));\n\
        provide (((c :: (circle: Num)) => c.circle * 3) \
        | ((q :: (square: Num)) => q.square * 4)) in.s";
    let outcome = support::checked(&file(source));
    assert_eq!(
        (
            nagelfluh::parse::print_type(&outcome.value),
            kinds(&outcome)
        ),
        ("Num".into(), vec![])
    );
}

/// A fold has the type its function gives: one pass, with every box inside a box taken as what
/// the function gives on all it takes [16.5]. Where the function may give nothing, that is a
/// type error.
#[test]
fn a_fold_has_the_type_its_function_gives() {
    let typed = |handlers: &str| {
        let source = format!(
            "in = given (tree: μ T. leaf: Num | node: (T, T));\n\
             provide fold ({handlers}) in.tree"
        );
        let outcome = support::checked(&file(&source));
        (
            nagelfluh::parse::print_type(&outcome.value),
            kinds(&outcome),
        )
    };
    let node = "((n :: (node: (Num, Num))) => n.node.0 + n.node.1)";
    let count = format!("((n :: (leaf: Num)) => 1) | {node}");
    assert_eq!(typed(&count), ("Num".into(), vec![]));
    let sum = format!("((n :: (leaf: Num)) => n.leaf) | {node}");
    assert_eq!(typed(&sum), ("Num".into(), vec![]));
    let whole_only = format!("((n :: (leaf: Num)) => n.leaf & lower Int) | {node}");
    assert!(typed(&whole_only).1.contains(&FindingKind::Nothing));
}

/// A fold that builds a longer tuple with every layer has a type too: the function says what
/// is under a layer.
#[test]
fn a_fold_that_builds_a_tuple_has_a_type() {
    let typed = |of_layer: &str| {
        let source = format!(
            "in = given (drink: (μ L. glass: () | layer: (Num, L)));\n\
             provide fold (((g :: (glass: ())) => ()) | ({of_layer})) in.drink"
        );
        kinds(&support::checked(&file(&source)))
    };
    assert_eq!(typed("(l :: (layer: (Num, Num*))) => l.layer"), []);
    assert_eq!(typed("(l :: (layer: Any)) => l.layer"), []);
    // A function that takes less under a layer than is there is not given it.
    assert!(typed("(l :: (layer: (Num, Num))) => l.layer").contains(&FindingKind::ArgumentDropped));
}

/// A relation between values is a type [28.10]: `math.above x` is the numbers larger than `x`,
/// and a function type whose result depends on its argument says what the function gives for
/// each argument. It is settled at each call, where the argument is known.
#[test]
fn a_relation_between_the_argument_and_the_result_is_a_type() {
    let ran = |term: &str| {
        let source = format!("use math;\nprovide {term}");
        let outcome = ran(&file(&source));
        (nagelfluh::parse::print(&outcome.value), kinds(&outcome))
    };
    assert_eq!(ran("math.above 3"), ("above 3".into(), vec![]));
    assert_eq!(
        ran("math.above 3 & math.below 5"),
        ("above 3 & below 5".into(), vec![])
    );
    assert_eq!(ran("4.5 & math.above 3"), ("4.5".into(), vec![]));
    assert_eq!(
        ran("3 & math.above 3"),
        ("!".into(), vec![FindingKind::Nothing])
    );
    assert_eq!(
        ran("math.above 2 & math.below 6 & lower Int"),
        ("3 | 4 | 5".into(), vec![])
    );
    let grows = "grows = (g :: (x :: Num) -> math.above x) => g;";
    assert_eq!(
        ran(&format!("{grows} grows ((x :: Num) => x + 1) 3")),
        ("4".into(), vec![])
    );
    let shrinks = format!("{grows} grows ((x :: Num) => x - 1) 3");
    assert_eq!(
        ran(&shrinks),
        ("!".into(), vec![FindingKind::ResultDropped])
    );
    // The pairs whose second is larger than the argument.
    let pairs = "after = (g :: (x :: Num) -> (Num, math.above x)) => g;";
    let kept = format!("{pairs} after ((x :: Num) => (x, x * 2)) 3");
    assert_eq!(ran(&kept), ("3, 6".into(), vec![]));
    let lost = format!("{pairs} after ((x :: Num) => (x, x)) 3");
    assert_eq!(ran(&lost), ("!".into(), vec![FindingKind::ResultDropped]));
}
