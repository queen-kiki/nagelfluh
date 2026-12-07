//! The surface syntax (SPEC, "How a term is written"): source texts, the values and types they
//! print as and the findings they give, for every former and every boundary of binding; that
//! what is printed reads back; and the example file.

use nagelfluh::parse::{
    Supply, SyntaxError, Warning, core_environment, evaluate_seen, format_term, parse_term,
    warnings,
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
    ("let x = 1; (x, 2)", "1, 2", "Num, Num"),
    ("((x :: Num) => (x, x)) 4", "4, 4", "Num, Num"),
    ("(x => x) #a", "#a", "#a@1"),
    (
        "(x :: Num) => (x, x)",
        "(x :: Num) => x, x",
        "Num -> (Num, Num)",
    ),
    ("x => y => (x, y)", "x => y => x, y", "Any -> Any -> Any"),
    (
        "(x :: Num | Text) => x",
        "(x :: Num | Text) => x",
        "(Num | Text) -> (Num | Text)",
    ),
    ("Num -> Num", "Num -> Num", "Num@2 -> Num@2"),
    (
        "((x :: Num) => (y :: Num) => (x, y)) 1",
        "(y :: Num) => 1, y",
        "Num -> (1@1, Num)",
    ),
    ("((f :: Num -> Num) => f 3) ((x :: Num) => x)", "3", "Num"),
    (
        "let f = (x :: Any) => (x, x); f (f 1)",
        "1, 1, 1, 1",
        "Num, Num, Num, Num",
    ),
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
    (
        "((x :: Num) => (y :: Num) => x) 1 \"a\"",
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
        ("l: Num -> Num", "l: (Num -> Num)"),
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

/// Each part of a tuple is given the whole argument, and a constant, data or a box, gives
/// itself: a file's root, definitions before a function, applies so.
#[test]
fn a_tuple_applied_gives_each_part_the_argument() {
    let pair = "(((x :: Num) => (x, x)), ((y :: Num) => {y})) 1";
    assert_eq!(value_of(pair), ("1, 1, {1}".into(), vec![]));
    let root = "(t: Num, ((x :: Num) => (a: x))) 1";
    assert_eq!(value_of(root), ("t: Num, a: 1".into(), vec![]));
    let labelled = "(f: ((x :: Num) => x), ((x :: Num) => (a: x))) 1";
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
    for source in ["{!}", "l: !", "(a: !, f: (x => x))", "{!, 1}"] {
        assert_eq!(value_of(source), ("!".into(), nothing.clone()), "{source}");
    }
    let both = "let h = (n :: Num) => 7; \
        let f1 = (p :: (a: Num, g: Num -> Num)) => (x :: Num) => (p.g x, x); \
        let f2 = (p :: (a: Text, g: Num -> Num)) => (x :: Text) => (p.a, x); \
        let both = (f1 | f2) (a: 1, g: h);";
    assert_eq!(value_of(&format!("{both} both 2")), ("7, 2".into(), vec![]));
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
    let generic = "let twice = (S :: Any) => (f :: S -> S) => (z :: S) => f (f z); \
        twice (lift (#a | #b)) (((x :: lift #a) => #b) | ((x :: lift #b) => #a)) #a";
    assert_eq!(value_of(generic), ("#a".into(), vec![]));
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
    let fine = "((g :: Num -> Num) => 0) ((x :: Num) => 1)";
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
    let same = "let same = (g :: (x :: Num) -> x) => g;";
    let kept = format!("{same} same ((x :: Num) => x) 3");
    assert_eq!(value_of(&kept), ("3".into(), vec![]));
    let other = format!("{same} same ((x :: Num) => 0) 3");
    assert_eq!(
        value_of(&other),
        ("!".into(), vec![FindingKind::ResultDropped])
    );
    let unused = format!("{same} same ((x :: Num) => 0)");
    assert_eq!(value_of(&unused).1, vec![]);
}

/// Alternatives of functions are one function: they fit a function type when together they
/// take all it takes, and what one of them does not take is not dropped.
#[test]
fn alternatives_of_functions_fit_a_function_type_together() {
    let either = "let either = ((x :: Num) => #n) | ((x :: Text) => #t);";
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
    let leaves = "fold (((n :: (leaf: Num)) => n.leaf) | ((n :: (node: Any)) => n.node)) \
        (node: (leaf: 5, node: (leaf: 6, leaf: 7)))";
    assert_eq!(value_of(leaves), ("5, 6, 7".into(), vec![]));
    assert_eq!(type_of(leaves).1, vec![]);
}

/// A name is the set of all its definitions in scope; none hides another, a parameter
/// included, and a definition repeated changes nothing [2.6].
#[test]
fn a_name_is_all_its_definitions_in_scope() {
    assert_eq!(
        value_of("let x = 1; let x = 2; x"),
        ("1 | 2".into(), vec![])
    );
    assert_eq!(value_of("let x = 1; let x = 1; x"), ("1".into(), vec![]));
    assert_eq!(
        value_of("let x = 1; ((x :: Num) => x) 2"),
        ("1 | 2".into(), vec![])
    );
    let overloaded = "let f = (x :: Num) => #n; let f = (x :: Text) => #t;";
    assert_eq!(
        value_of(&format!("{overloaded} f \"a\"")),
        ("#t".into(), vec![])
    );
    assert_eq!(
        value_of(&format!("{overloaded} f 1")),
        ("#n".into(), vec![])
    );
    assert_eq!(type_of(&format!("{overloaded} f (1 | \"a\")")).1, vec![]);
}

/// The warnings of the file `source`, without the standard library, in words.
fn warned(source: &str) -> Vec<String> {
    let parsed = file(&format!("#![no_std]\n{source}"));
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
            "def f :: Num -> Any = (x :: Num) => #n;\n\
             def f :: Text -> Any = (x :: Text) => #t;",
            &[],
        ),
        (
            "def g :: Num -> Any = (x :: Num) => #a;\n\
             def g :: Num -> Any = (x :: Num) => #b;",
            &[same],
        ),
        (
            "def h :: Num -> Any = (x :: Num) => #a;\n\
             def h :: Int -> Any = (x :: Int) => #b;",
            &[overlapping],
        ),
        (
            "def k :: Num -> Num -> Any = (x :: Num) => (y :: Num) => #a;\n\
             def k :: Num -> Text -> Any = (x :: Num) => (y :: Text) => #b;",
            &[],
        ),
        (
            "def c :: Any = 1;\ndef c :: Any = 2;",
            &["multiple definitions of constant"],
        ),
        (
            "def d :: Any = 1 | 2;\ndef d :: Any = 1;",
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
    let source = "def r :: Any = (a: 1) | (a: 2, b: 3);\nuse r.*;\ndef main :: Any = a;";
    assert_eq!(warned(source), ["use leaves out b"]);
    let main = ran(&file(&format!("#![no_std]\n{source}")));
    assert_eq!(nagelfluh::parse::print(&main.value), "1 | 2");
}

#[test]
fn a_former_without_its_operands_does_not_parse() {
    for source in ["unbox", "fold", "fold (x => x)", "Univ"] {
        let errors = parse_term(source, &core_environment()).unwrap_err();
        assert!(
            matches!(errors.as_slice(), [SyntaxError::Unexpected { .. }]),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn a_keyword_is_never_a_name() {
    for source in ["let unbox = 1; unbox", "(Num => Num)", "let key = 1; key"] {
        assert!(parse_term(source, &core_environment()).is_err(), "{source}");
    }
}

#[test]
fn an_atom_may_be_written_with_a_keyword() {
    assert_eq!(
        value_of("#fold, #Num, #mu, #μ"),
        ("#fold, #Num, #mu, #μ".into(), vec![])
    );
}

#[test]
fn a_universe_holds_the_types_of_its_level() {
    assert_eq!(value_of("(Num :: Univ 1)"), ("Num".into(), vec![]));
    assert_eq!(
        value_of("((Num, Text) :: Univ 1)"),
        ("Num, Text".into(), vec![])
    );
    assert_eq!(value_of("(Univ 1 :: Univ 2)").1, vec![]);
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
        let source = format!("given in :: (x: Num);\ndef main :: Any = {term};");
        let mut found = kinds(&support::checked(&file(&source)));
        // The type of `main` asks again whether its value is something.
        found.dedup();
        found
    };
    assert_eq!(typed("in.x"), []);
    assert_eq!(typed("((y :: Num) => (y, y)) in.x"), []);
    // What a number shares with the whole numbers may be nothing.
    assert_eq!(typed("in.x & lower Int"), [FindingKind::Nothing]);
    assert_eq!(
        typed("((y :: Num) => (y, y)) (in.x & lower Int)"),
        [FindingKind::Nothing]
    );
    // A function that does not take every number is not given one.
    let dropped = typed("((y :: Int) => y) in.x");
    assert_eq!(dropped.first(), Some(&FindingKind::ArgumentDropped));
}

/// Alternatives of functions that together take an argument give, for one that is not known,
/// the join of what each gives.
#[test]
fn alternatives_that_take_an_argument_together_give_something() {
    let source = "given in :: (s: (circle: Num | square: Num));\n\
        def main :: Any = (((c :: (circle: Num)) => {c.circle}) \
        | ((q :: (square: Num)) => {q.square})) in.s;";
    let outcome = support::checked(&file(source));
    assert_eq!(
        (
            nagelfluh::parse::print_type(&outcome.value),
            kinds(&outcome)
        ),
        ("{Num}".into(), vec![])
    );
}

/// A fold has the type its function gives: one pass, with every box inside a box taken as what
/// the function gives on all it takes [16.5]. Where the function may give nothing, that is a
/// type error.
#[test]
fn a_fold_has_the_type_its_function_gives() {
    let typed = |handlers: &str| {
        let source = format!(
            "given in :: (tree: μ T. leaf: Num | node: (T, T));\n\
             def main :: Any = fold ({handlers}) in.tree;"
        );
        let outcome = support::checked(&file(&source));
        (
            nagelfluh::parse::print_type(&outcome.value),
            kinds(&outcome),
        )
    };
    let node = "((n :: (node: (Num, Num))) => n.node.0)";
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
            "given in :: (drink: (μ L. glass: () | layer: (Num, L)));\n\
             def main :: Any = fold (((g :: (glass: ())) => ()) | ({of_layer})) in.drink;"
        );
        kinds(&support::checked(&file(&source)))
    };
    assert_eq!(typed("(l :: (layer: (Num, Num*))) => l.layer"), []);
    assert_eq!(typed("(l :: (layer: Any)) => l.layer"), []);
    // A function that takes less under a layer than is there is not given it.
    assert!(typed("(l :: (layer: (Num, Num))) => l.layer").contains(&FindingKind::ArgumentDropped));
}
