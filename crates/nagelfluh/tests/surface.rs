//! The surface syntax: source texts and the values they print as, and the findings they give,
//! for every construct and every boundary of precedence; printing and parsing back; generated
//! programs written as source. The operators are bound here to functions that tag their
//! argument, so the tables show how they group. Over 300 lines: tables of cases, one per
//! construct and boundary.

use nagelfluh::{
    host::Host,
    kernel::{Program, Ran, Severity, Term, alternatives, evaluate, run, same, sum, tuple},
    parse::{
        Environment, Parsed, Supply, core_environment, evaluate_parsed, message, parse_file,
        parse_term, print, print_type,
    },
};

mod support;

use support::generate::{Generator, Seed, value};

/// The binary operators' names, each bound to `x => y => {#name, x, y}`.
const BINARY: [&str; 4] = ["add", "sub", "mul", "div"];
/// Seeds of the generated cases.
const SEEDS: u64 = 300;
/// Nesting of generated values and programs.
const DEPTH: u32 = 3;
/// Givens of a generated program, bound in the environment as `g0`, `g1`.
const GIVENS: usize = 2;

fn environment() -> Environment {
    let mut environment = core_environment();
    let sources = BINARY
        .iter()
        .map(|name| (*name, format!("x => y => {{#{name}, x, y}}")))
        .chain([("neg", "x => {#neg, x}".to_owned())]);
    for (name, source) in sources {
        let tagging = parse_term(&source, &environment).unwrap();
        let function = evaluate(&tagging.program, &[]).unwrap();
        environment.insert(name.to_owned(), function);
    }
    environment
}

/// The value printed, run on the types of the givens where there are any; or the syntax errors.
fn value_of(source: &str) -> String {
    let parsed = match parse_term(source, &environment()) {
        Ok(parsed) => parsed,
        Err(errors) => return syntax_errors(&errors),
    };
    let ran = evaluate_parsed(&parsed, values_or_types(&parsed)).unwrap();
    ran.value.map_or("stopped".to_owned(), |v| print(&v))
}

/// No values for a program without givens; the types of its givens for one with some.
fn values_or_types(parsed: &Parsed) -> Supply<'static> {
    match parsed.givens.is_empty() {
        true => Supply::Values(&[]),
        false => Supply::Types,
    }
}

fn syntax_errors(errors: &[nagelfluh::parse::SyntaxError]) -> String {
    let all: Vec<String> = errors.iter().map(|e| format!("error: {e}")).collect();
    all.join("; ")
}

/// The findings of a run, each as severity, message and the source at its place.
fn findings_of(source: &str, supply: fn(&Parsed) -> Supply<'static>) -> String {
    let parsed = parse_term(source, &environment()).unwrap();
    let Ran { findings, .. } = evaluate_parsed(&parsed, supply(&parsed)).unwrap();
    let all: Vec<String> = findings
        .iter()
        .map(|finding| {
            let severity = match finding.severity() {
                Severity::Error => "error",
                Severity::Warning => "warning",
                Severity::Note => "note",
            };
            let at = finding
                .place
                .and_then(|p| parsed.span(p))
                .map_or("", |span| &source[span]);
            let said = message(
                &finding.kind,
                finding.misfit.as_ref(),
                Some((source, &parsed)),
            );
            format!("{severity}: {said} at `{at}`")
        })
        .collect();
    all.join("; ")
}

fn types(_: &Parsed) -> Supply<'static> {
    Supply::Types
}

#[track_caller]
fn check(cases: &[(&str, &str)], of: impl Fn(&str) -> String) {
    let failures: Vec<String> = cases
        .iter()
        .filter_map(|(source, want)| {
            let got = of(source);
            (got != *want).then(|| format!("{source}\n    want {want}\n    got  {got}"))
        })
        .collect();
    assert!(
        failures.is_empty(),
        "{} wrong:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn every_construct() {
    check(
        &[
            ("2", "2"),
            ("1.5", "1.5"),
            ("\"a\\\"b\"", "\"a\\\"b\""),
            ("Num, Text", "Num, Text"),
            ("#x", "#x"),
            ("!", "!"),
            ("()", "()"),
            ("{}", "{}"),
            ("{1, 2}", "{1, 2}"),
            ("Atom@1*", "Atom@1*"),
            ("lift #true", "#true@1"),
            ("lift 1", "1@1"),
            ("1@1", "1@1"),
            ("1.5@2", "1.5@2"),
            ("\"a\"@1", "\"a\"@1"),
            ("#x@1", "#x@1"),
            ("#x@0", "#x"),
            ("1 | 2", "1 | 2"),
            ("1, 2", "1, 2"),
            ("l: 1", "l: 1"),
            ("l: Num", "l: Num"),
            ("l: ()", "l: ()"),
            ("l: (m: 1)", "l: (m: 1)"),
            ("(1, 2).1", "2"),
            ("(l: 1, m: 2).m", "2"),
            ("(l: 1, l: Num).l", "1 | Num"),
            ("(l: 1, l: Num).l@0", "1"),
            ("(l: 1, l: Num).l@1", "Num"),
            ("(x => x) 1", "1"),
            ("x => x", "x => x"),
            ("(x :: Num) => x", "(x :: Num) => x"),
            ("((x :: Num) => x, x) 1.5", "1.5, 1.5"),
            ("(x :: Num) -> Num", "Num -> Num"),
            ("Num -> Num", "Num -> Num"),
            ("1 :: Num", "1"),
            ("1 | \"a\" :: Num", "1"),
            ("x = 1; x, x", "1, 1"),
            ("given (a: Num)", "a: Num"),
            ("1 + 2", "add: (1, 2)"),
            ("-1", "neg: 1"),
            ("1 // a comment\n, 2", "1, 2"),
            ("(x ↦ y ↦ x) 1 2", "1"),
            ("(1 → 2) 1", "2"),
        ],
        value_of,
    );
}

/// For each pair of adjacent levels of the grammar, a case that shows which binds tighter.
#[test]
fn precedence() {
    check(
        &[
            // `::` is looser than `|`.
            ("\"a\" | 1 :: Num", "1"),
            // `|` is looser than `,`.
            ("1, 2 | 3", "1, 2 | 3"),
            // `,` is looser than `l:`, and `l:` than `->`.
            ("l: 1, 2", "l: 1, 2"),
            ("(l: 1 -> 2, 3).l 1", "2"),
            // `->` is looser than `+` and right associative.
            ("(1 + 2 -> 5) (1 + 2)", "5"),
            ("(1 -> 2 -> 3) 1 2", "3"),
            // `+` is looser than `*`; both are left associative.
            ("1 + 2 * 3", "add: (1, mul: (2, 3))"),
            ("1 - 2 - 3", "sub: (sub: (1, 2), 3)"),
            ("1 / 2 / 3", "div: (div: (1, 2), 3)"),
            // `*` is looser than unary `-` and `lift`.
            ("-1 * 2", "mul: (neg: 1, 2)"),
            ("lift 1, 2", "1@1, 2"),
            // Unary `-` and `lift` are looser than application.
            ("-(x => x) 1", "neg: 1"),
            ("lift (x => x) 1", "1@1"),
            // Application is looser than projection, and left associative.
            ("(x => (x, 5)) (1, 2).1", "2, 5"),
            ("(x => y => x) 1 2", "1"),
            // A lambda's body is a sum: `::` is outside it, `,` and `|` inside.
            ("x => x, 1 :: Num", "!"),
            ("(x => x, 1 | 2) 0", "0, 1 | 2"),
            ("((x :: Num) => x | \"b\") 1", "1 | \"b\""),
            // A definition reaches to the end; its value ends at `;`.
            ("x = 1, 2; x | 3", "1, 2 | 3"),
            // `given` takes a primary.
            ("given (a: Num).a", "Num"),
        ],
        value_of,
    );
}

#[test]
fn corners() {
    check(
        &[
            // A definition of `!` is not a function applied: the rest stays.
            ("x = !; 5", "5"),
            ("x = !; x, 5", "!"),
            // Definitions shadow, also inside a lambda body.
            ("x = 1; (y => x = 2; x, y) 3", "2, 3"),
            ("x = 1; (y => x = 2; x) 3, x", "2, 1"),
            ("x = 1; x = 2; x", "2"),
            ("x = 1; (x => x) 2", "2"),
            // Givens of one label are one input; the type may use the definitions above it.
            ("given (a: Num), given (a: Num)", "a: Num, a: Num"),
            ("given (a: Num), given (b: Num)", "a: Num, b: Num"),
            ("T = (a: Num, b: Text); p = given T; p.b, p.a", "Text, Num"),
            ("l: (1, lift 1)", "l: (1, 1@1)"),
            ("{l: 1}", "{l: 1}"),
            ("lift (l: 1)", "l: 1@1"),
            ("(l: 1, l: Num).l@2", "!"),
            ("(1, 2, 3).0.1", "!"),
            // An unbound name, the operators unbound in the core, and syntax errors.
            ("foo", "error: foo is not defined"),
            ("x => y", "error: y is not defined"),
            (
                "(t => given t) 1",
                "error: type of a given uses parameter t",
            ),
            (
                "given (given (a: Num))",
                "error: given in the type of a given",
            ),
        ],
        value_of,
    );
}

#[test]
fn operators_are_bound_in_the_core() {
    assert!(parse_term("1 + -2", &core_environment()).is_ok());
}

#[test]
fn syntax_errors_have_spans() {
    let environment = core_environment();
    for (source, span) in [
        ("", 0..0),
        ("x =>", 4..4),
        ("(1, 2", 5..5),
        ("1,", 2..2),
        ("\"abc", 0..4),
        ("x |-> x", 3..5),
        ("t.1e5", 2..5),
        ("Atom@1.5", 5..8),
    ] {
        let errors = parse_term(source, &environment).unwrap_err();
        assert_eq!(errors[0].span(), span, "{source}: {errors:?}");
    }
}

#[test]
fn findings_at_their_places() {
    check(
        &[
            (
                "((x :: Num) => x, x) \"a\"",
                "error: nothing fits: \"a\" does not fit Num at `((x :: Num) => x, x) \"a\"`",
            ),
            (
                "((x :: Num) => x) (1 | \"a\")",
                "warning: part dropped: \"a\" does not fit Num at `((x :: Num) => x) (1 | \"a\")`",
            ),
            (
                "(1 | \"a\") :: Num",
                "warning: part dropped: \"a\" does not fit Num at `(1 | \"a\") :: Num`",
            ),
            (
                "\"a\" :: Num",
                "error: nothing fits: \"a\" does not fit Num at `\"a\" :: Num`",
            ),
            ("! :: Num", ""),
            (
                "x = 1 :: Text; 5",
                "error: nothing fits: 1 does not fit Text at `1 :: Text`",
            ),
            ("1 2", "error: not a function at `1 2`"),
            ("(1, 2).5", "error: past the end at `(1, 2).5`"),
            (
                "(1 | (1, 2)).1",
                "warning: past the end of some at `(1 | (1, 2)).1`",
            ),
            ("(l: 1).m", "error: label missing at `(l: 1).m`"),
            ("(l: 1).l@1", "error: label missing at `(l: 1).l@1`"),
            ("(x => x.m) (l: 1)", "error: label missing at `x.m`"),
            (
                "(x => x x) (x => x x)",
                "error: did not finish within 10000 applications at `x x`",
            ),
            (
                "p = given (a: Num); ((x :: Text) => x) p.a",
                "error: nothing fits: Num does not fit Text at `((x :: Text) => x) p.a`",
            ),
        ],
        |source| findings_of(source, values_or_types),
    );
}

#[test]
fn checked_types() {
    check(
        &[
            ("p = given (a: Num); p.a", "Num"),
            ("((x :: Num) => x, x) 1.5", "1.5@1, 1.5@1"),
            ("l: given (a: Num)", "l: (a: Num)"),
            ("(x :: Num) => x", "(x :: Num) -> x"),
        ],
        |source| {
            let parsed = parse_term(source, &environment()).unwrap();
            let ran = evaluate_parsed(&parsed, Supply::Types).unwrap();
            print(&ran.value.unwrap())
        },
    );
    check(
        &[
            (
                "((x :: Num) => x) (given (a: Text)).a",
                "error: nothing fits: Text does not fit Num at `((x :: Num) => x) (given (a: Text)).a`",
            ),
            (
                "((t :: Text) => t) 1",
                "error: nothing fits: Num does not fit Text at `((t :: Text) => t) 1`",
            ),
        ],
        |source| findings_of(source, types),
    );
}

#[test]
fn givens_take_values() {
    let parsed = parse_term(
        "p = given (a: Num); q = given (b: Num); q.b, p.a",
        &environment(),
    )
    .unwrap();
    let values = [value_of_source("1"), value_of_source("2")];
    let ran = evaluate_parsed(&parsed, Supply::Values(&values)).unwrap();
    assert_eq!(print(&ran.value.unwrap()), "2, 1");
    assert!(evaluate_parsed(&parsed, Supply::Values(&values[..1])).is_err());
}

fn value_of_source(source: &str) -> Term {
    evaluate(&parse_term(source, &environment()).unwrap().program, &[]).unwrap()
}

#[test]
fn files() {
    let environment = environment();
    let parsed = parse_file(
        "a = 1;\nb = a, a;\nprovide b, a;",
        &environment,
        &Host::new(),
    )
    .unwrap();
    assert_eq!(print(&evaluate(&parsed.program, &[]).unwrap()), "1, 1, 1");
    let twice = parse_file("a = 1;\na = 2;\nprovide a", &environment, &Host::new()).unwrap_err();
    assert_eq!(twice.len(), 1);
    assert_eq!(twice[0].to_string(), "a is defined twice");
    assert_eq!(twice[0].span(), 7..8);
    let none = parse_file("a = 1;", &environment, &Host::new()).unwrap_err();
    assert_eq!(none[0].to_string(), "no provide");
}

/// The cases of the old `tests/reduce.rs` and `tests/records.rs` that still mean something,
/// in the new syntax.
#[test]
fn old_cases() {
    check(
        &[
            ("42", "42"),
            ("\"hi\"", "\"hi\""),
            ("\"\"", "\"\""),
            ("(x => \"c\") 1", "\"c\""),
            ("(x => x x) 1", "!"),
            ("(x => y => x) 1", "y => 1"),
            ("(x => y => y) 1 2", "2"),
            ("x => (y => y) x", "x => (y => y) x"),
            ("(f => f 1) (x => x)", "1"),
            ("(x => (a => b => a) x) 1 2", "1"),
            ("(x => (a => b => b) x) 1 2", "2"),
            ("(z => (x => z) 1) 5", "5"),
            ("x => x => x", "x => x => x"),
            ("(x => x => x) 1 2", "2"),
            (
                "(m => n => f => x => m f (n f x)) (f => x => f (f x)) (f => x => f x) (y => {y}) #z",
                "{{z: ()}}",
            ),
            ("()", "()"),
            ("(1, (2, 3))", "1, 2, 3"),
            ("((1))", "1"),
            ("((x => x) 1, 2)", "1, 2"),
            ("(x => (x, \"s\")) 1", "1, \"s\""),
            ("(1, 2).0", "1"),
            ("((1, 2), 3).0.1", "!"),
            ("(p => p.1) (1, 2)", "2"),
            ("(1, (x => x) 2).1", "2"),
            ("(1, 2).5", "!"),
            ("().0", "!"),
            ("1.0", "1"),
            ("(x => x).0", "x => x"),
            ("{1.0}", "{1}"),
            ("(1.0, {2.0, 3.0})", "1, {2, 3}"),
            ("(x: 1.0, y: 2.0).y", "2"),
            ("(x: (1.0, 2.0), y: 3.0).x", "1, 2"),
            ("(x: 1.0, y: 2.0).1", "y: 2"),
            ("(1.0, {2.0}).1", "{2}"),
            ("(1.0, x: 2.0).x", "2"),
            ("(#p, x: 2.0).1", "x: 2"),
            ("r = (x: 1.0, y: #p) :: (x: Num, y: lift #p); r.y", "#p"),
            ("(x: 1.0, y: 2.0) :: (y: Num, x: Num)", "!"),
            ("(x: 1.0).y", "!"),
            ("(x: 1.0, x: 2.0).x", "1 | 2"),
            (
                "fs = (double: ((x :: Num) => x, x), one: 1.0); fs.double 3.0",
                "3, 3",
            ),
            ("{(x :: Num) => x}", "{(x :: Num) => x}"),
        ],
        value_of,
    );
}

#[test]
fn equal_programs_give_equal_values() {
    assert!(same(&value_of_source("(x => x) 1"), &value_of_source("1")));
    assert_eq!(
        value_of_source("x => y => x"),
        value_of_source("a => b => a")
    );
    assert_ne!(
        value_of_source("x => y => x"),
        value_of_source("x => y => y")
    );
    assert!(!same(&value_of_source("1"), &value_of_source("\"1\"")));
}

/// Random values without functions and unknowns print as source that parses back to them.
#[test]
fn printing_reads_back() {
    for seed in 0..SEEDS {
        let written = value(&mut Seed(seed), DEPTH);
        let source = print(&written);
        let read = value_of_source(&source);
        assert!(same(&read, &written), "{written}\n{source}\n{read}");
    }
}

/// Generated programs, written as source with their givens bound in the environment, give the
/// value the generated program gives.
#[test]
fn generated_programs_read_back() {
    for seed in 0..SEEDS {
        let mut generator = Generator::new(seed);
        let program = generator.program(GIVENS, DEPTH);
        let values: Vec<Term> = (0..GIVENS).map(|_| value(&mut generator.seed, 1)).collect();
        let mut environment = environment();
        for (position, v) in values.iter().enumerate() {
            environment.insert(format!("g{position}"), v.clone());
        }
        let source = source_of(&program, GIVENS, 0);
        let parsed = parse_term(&source, &environment).unwrap();
        let want = run(&program, &values).value;
        let got = run(&parsed.program, &[]).value;
        let agree = match (&want, &got) {
            (Some(want), Some(got)) => same(want, got),
            (None, None) => true,
            _ => false,
        };
        assert!(agree, "{program}\n{source}\n{want:?}\n{got:?}");
    }
}

/// `program` as source: a variable bound by a lambda at depth `d` is `v{d}`, a free one `g{i}`
/// with `g0` outermost; a constant as `print` writes it, or `lift` of its level-0 version
/// when it is on level 1.
fn source_of(program: &Program, givens: usize, depth: usize) -> String {
    let of = |p: &Program| source_of(p, givens, depth);
    let list = |parts: &[Program], separator: &str, empty: &str| match parts {
        [] => empty.to_owned(),
        _ => parts
            .iter()
            .map(|p| format!("({})", of(p)))
            .collect::<Vec<_>>()
            .join(separator),
    };
    match program {
        Program::Variable(index) if *index < depth => format!("v{}", depth - 1 - index),
        Program::Variable(index) => format!("g{}", givens - 1 - (index - depth)),
        Program::Constant(term) => constant(term),
        Program::Tuple(parts) => list(parts, ", ", "()"),
        Program::Sum(parts) => list(parts, " | ", "!"),
        Program::Project(inside, position) => format!("({}).{position}", of(inside)),
        Program::Get(inside, name) => format!("({}).{name}", of(inside)),
        Program::Apply(function, argument) => format!("({}) ({})", of(function), of(argument)),
        Program::Lambda { domain, body, .. } => format!(
            "((v{depth} :: {}) => ({}))",
            of(domain),
            source_of(body, givens, depth + 1)
        ),
        Program::At(_, inside) => of(inside),
        other => panic!("not generated: {other}"),
    }
}

fn constant(term: &Term) -> String {
    let printed = print(term);
    let reads_back = parse_term(&printed, &environment())
        .ok()
        .and_then(|parsed| evaluate(&parsed.program, &[]).ok())
        .is_some_and(|read| same(&read, term));
    match reads_back {
        true => printed,
        false => format!("lift ({})", print(&lowered(term))),
    }
}

/// `term` one level down, atom by atom.
fn lowered(term: &Term) -> Term {
    let words: Vec<Term> = alternatives(term)
        .iter()
        .map(|word| {
            let atoms: Vec<Term> = word.iter().map(|a| a.lower_atom().unwrap()).collect();
            tuple(&atoms).unwrap()
        })
        .collect();
    sum(&words).unwrap()
}

/// The value of `source` in the core environment, whose operators are the arithmetic builtins.
fn computed_value_of(source: &str) -> String {
    let parsed = parse_term(source, &core_environment()).unwrap();
    let ran = evaluate_parsed(&parsed, Supply::Values(&[])).unwrap();
    ran.value.map_or("stopped".to_owned(), |v| print(&v))
}

fn computed_type_of(source: &str) -> String {
    let parsed = parse_term(source, &core_environment()).unwrap();
    let ran = evaluate_parsed(&parsed, Supply::Types).unwrap();
    ran.value.map_or("stopped".to_owned(), |v| print(&v))
}

/// The checked type of `source` as people read a type (`print_type`).
fn type_as_read(source: &str) -> String {
    let parsed = parse_term(source, &core_environment()).unwrap();
    let ran = evaluate_parsed(&parsed, Supply::Types).unwrap();
    ran.value.map_or("stopped".to_owned(), |v| print_type(&v))
}

#[test]
fn checked_types_read_as_types_are_written() {
    check(
        &[
            ("1", "Num"),
            ("\"a\"", "Text"),
            ("{1}", "{Num}"),
            ("(x :: Num) => x + 1", "Num -> Num"),
            ("(a :: Num) => (b :: Text) => a", "Num -> Text -> Num"),
            ("(p :: (Num, Num)) => p", "(Num, Num) -> (Num, Num)"),
            ("(f :: Num -> Num) => f 1", "(Num -> Num) -> Num"),
            ("x => x", "Any -> Any"),
        ],
        type_as_read,
    );
}

#[test]
fn arrows_print_as_written() {
    check(
        &[
            ("Num -> Num", "Num -> Num"),
            ("(Num -> Num) -> Num", "(Num -> Num) -> Num"),
            ("Any -> Num", "Any -> Num"),
            ("(x :: Num) -> x", "(x :: Num) -> x"),
            ("(f :: Num -> Num) => f 1", "(f :: Num -> Num) => f 1"),
        ],
        computed_value_of,
    );
}

#[test]
fn arithmetic() {
    check(
        &[
            ("1 + 2 * 3", "7"),
            ("(1 + 2) * 3", "9"),
            ("8 / 4 / 2", "1"),
            ("1 - 2 - 3", "-4"),
            ("-2 * 3", "-6"),
            ("- -2", "2"),
            ("2 * -3", "-6"),
            ("(1, 2, 3) * 2", "2, 4, 6"),
            ("(1, 2) - (3, 5)", "-2, -3"),
            ("a = 2; -a", "-2"),
            ("square = (x :: Num) => x * x; square 3", "9"),
        ],
        computed_value_of,
    );
}

#[test]
fn checked_types_of_arithmetic() {
    check(
        &[
            ("1 + 2", "3@1"),
            ("p = given (x: Num, y: Num); p.x * p.x + p.y", "Num"),
            ("p = given (x: Num); (p.x, 1) * 2", "Num, 2@1"),
            (
                "p = given (x: Num); f = (v :: Num) => v * v + 1; f p.x",
                "Num",
            ),
        ],
        computed_type_of,
    );
}

/// Negative numbers print as source that reads back to them. The negation is computed in f32, so
/// the numbers are f32 values.
#[test]
fn negative_numbers_read_back() {
    for x in [-1.0, -0.5, -0.0, -0.0009765625, -123.25] {
        let written = sum(&[evaluate_number(x), evaluate_number(-x)]).unwrap();
        let source = print(&written);
        let read = evaluate(
            &parse_term(&source, &core_environment()).unwrap().program,
            &[],
        );
        assert!(same(&read.unwrap(), &written), "{source}");
    }
}

fn evaluate_number(x: f64) -> Term {
    nagelfluh::kernel::number(x, 0)
}
