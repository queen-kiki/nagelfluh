//! Whatever fails in a run fails one level up, on random programs: when the check of a program
//! finds nothing, then on whatever value of the given's type it is run, the run finds nothing,
//! its value is something, and the checked value bounds the lift of it.

mod support;

use nagelfluh_core::{
    data::Data,
    program::Program,
    run::{check, run},
    value::Value,
};
use proptest::prelude::*;
use support::{label, name, programs::*, sum_of};

/// A program over two givens, written without counting binders.
#[derive(Clone, Debug)]
enum Shape {
    Given,
    /// The other given.
    Other,
    /// The parameter of the nearest lambda; the given outside every lambda.
    Parameter,
    Constant(Vec<bool>),
    Sum(Box<Shape>, Box<Shape>),
    Tuple(Box<Shape>, Box<Shape>),
    Fit(Box<Shape>, Vec<bool>),
    /// `value & names`
    Meet(Box<Shape>, Vec<bool>),
    Boxed(Box<Shape>),
    Get(Box<Shape>),
    /// `((x :: domain) => body) argument`
    Call {
        domain: Vec<bool>,
        body: Box<Shape>,
        argument: Box<Shape>,
    },
    /// `(f & (from -> to)) argument` for `f = (x :: domain) => body`
    Restricted {
        domain: Vec<bool>,
        body: Box<Shape>,
        from: Vec<bool>,
        to: Vec<bool>,
        argument: Box<Shape>,
    },
    Unboxed(Box<Shape>),
    /// `of.leaf`, or `of.node`
    Field(bool, Box<Shape>),
    /// `given argument`
    AskGiven(Box<Shape>),
    /// `((f :: from -> to) => f argument) given`
    HandGiven {
        from: Vec<bool>,
        to: Vec<bool>,
        argument: Box<Shape>,
    },
    /// `x = value; body`
    Define(Box<Shape>, Box<Shape>),
    /// `fold ((b :: l: Any) => body) of`
    Fold {
        body: Box<Shape>,
        of: Box<Shape>,
    },
    /// `(((x :: first) => one) | ((x :: second) => other)) argument`
    Either {
        first: Vec<bool>,
        one: Box<Shape>,
        second: Vec<bool>,
        other: Box<Shape>,
        argument: Box<Shape>,
    },
    /// `((f :: from -> to) => f argument) ((x :: domain) => body)`
    Handed {
        domain: Vec<bool>,
        body: Box<Shape>,
        from: Vec<bool>,
        to: Vec<bool>,
        argument: Box<Shape>,
    },
}

/// The names `#a`, `#b`, `#c` chosen by `chosen`, as one piece of data.
fn names(chosen: &[bool]) -> Data {
    let all = ["a", "b", "c"];
    sum_of(
        &all.iter()
            .zip(chosen)
            .filter(|(_, chosen)| **chosen)
            .map(|(each, _)| name(each))
            .collect::<Vec<_>>(),
    )
}

fn choice() -> impl Strategy<Value = Vec<bool>> {
    prop::collection::vec(any::<bool>(), 3)
}

fn shape() -> impl Strategy<Value = Shape> {
    let leaf = prop_oneof![
        Just(Shape::Given),
        Just(Shape::Other),
        Just(Shape::Parameter),
        choice().prop_map(Shape::Constant)
    ];
    leaf.prop_recursive(5, 48, 3, |inner| {
        let boxed = || inner.clone().prop_map(Box::new);
        prop_oneof![
            (boxed(), boxed()).prop_map(|(first, second)| Shape::Sum(first, second)),
            (boxed(), boxed()).prop_map(|(first, second)| Shape::Tuple(first, second)),
            (boxed(), choice()).prop_map(|(value, to)| Shape::Fit(value, to)),
            (boxed(), choice()).prop_map(|(value, with)| Shape::Meet(value, with)),
            boxed().prop_map(Shape::Boxed),
            boxed().prop_map(Shape::Get),
            (choice(), boxed(), boxed()).prop_map(|(domain, body, argument)| Shape::Call {
                domain,
                body,
                argument
            }),
            (choice(), boxed(), choice(), choice(), boxed()).prop_map(
                |(domain, body, from, to, argument)| Shape::Restricted {
                    domain,
                    body,
                    from,
                    to,
                    argument
                }
            ),
            boxed().prop_map(Shape::Unboxed),
            (any::<bool>(), boxed()).prop_map(|(leaf, of)| Shape::Field(leaf, of)),
            boxed().prop_map(Shape::AskGiven),
            (choice(), choice(), boxed()).prop_map(|(from, to, argument)| Shape::HandGiven {
                from,
                to,
                argument
            }),
            (boxed(), boxed()).prop_map(|(value, body)| Shape::Define(value, body)),
            (boxed(), boxed()).prop_map(|(body, of)| Shape::Fold { body, of }),
            (choice(), boxed(), choice(), boxed(), boxed()).prop_map(
                |(first, one, second, other, argument)| Shape::Either {
                    first,
                    one,
                    second,
                    other,
                    argument
                }
            ),
            (choice(), boxed(), choice(), choice(), boxed()).prop_map(
                |(domain, body, from, to, argument)| Shape::Handed {
                    domain,
                    body,
                    from,
                    to,
                    argument
                }
            ),
        ]
    })
}

/// The program of a shape, `depth` lambdas in.
fn program(shape: &Shape, depth: usize) -> Program {
    let function =
        |domain: &[bool], body: &Shape| lambda(constant(names(domain)), program(body, depth + 1));
    match shape {
        Shape::Given => var(depth),
        Shape::Other => var(depth + 1),
        Shape::Parameter => var(0),
        Shape::Constant(chosen) => constant(names(chosen)),
        Shape::Sum(first, second) => sum(program(first, depth), program(second, depth)),
        Shape::Tuple(first, second) => tuple(program(first, depth), program(second, depth)),
        Shape::Fit(value, to) => fit(program(value, depth), constant(names(to))),
        Shape::Meet(value, with) => Program::Meet(
            std::sync::Arc::new(program(value, depth)),
            std::sync::Arc::new(constant(names(with))),
        ),
        Shape::Boxed(content) => boxed(Some("l"), program(content, depth)),
        Shape::Get(of) => get("l", program(of, depth)),
        Shape::Call {
            domain,
            body,
            argument,
        } => apply(function(domain, body), program(argument, depth)),
        Shape::Restricted {
            domain,
            body,
            from,
            to,
            argument,
        } => {
            let to_type = arrow(constant(names(from)), constant(names(to)));
            apply(
                fit(function(domain, body), to_type),
                program(argument, depth),
            )
        }
        Shape::Unboxed(of) => unbox(Some("l"), program(of, depth)),
        Shape::Field(leaf, of) => get(if *leaf { "leaf" } else { "node" }, program(of, depth)),
        Shape::AskGiven(argument) => apply(var(depth), program(argument, depth)),
        Shape::HandGiven { from, to, argument } => {
            let takes = arrow(constant(names(from)), constant(names(to)));
            apply(
                lambda(takes, apply(var(0), program(argument, depth + 1))),
                var(depth),
            )
        }
        Shape::Define(value, body) => define(program(value, depth), program(body, depth + 1)),
        Shape::Fold { body, of } => {
            let any_box = Data::anything().unwrap().boxed(label("l"));
            fold(
                lambda(constant(any_box), program(body, depth + 1)),
                program(of, depth),
            )
        }
        Shape::Either {
            first,
            one,
            second,
            other,
            argument,
        } => apply(
            sum(function(first, one), function(second, other)),
            program(argument, depth),
        ),
        Shape::Handed {
            domain,
            body,
            from,
            to,
            argument,
        } => {
            let takes = arrow(constant(names(from)), constant(names(to)));
            apply(
                lambda(takes, apply(var(0), program(argument, depth + 1))),
                function(domain, body),
            )
        }
    }
}

/// Whatever fails in a run fails one level up: when the check found nothing, the run finds
/// nothing, its value is something, and the checked value bounds its lift. A check that
/// found something promises nothing.
fn clean_check_means_clean_run(
    checked: &nagelfluh_core::run::Outcome,
    ran: &nagelfluh_core::run::Outcome,
) -> Result<(), TestCaseError> {
    if !checked.findings.is_empty() {
        return Ok(());
    }
    prop_assert_eq!(&ran.findings, &[]);
    prop_assert!(ran.value.is_present().unwrap());
    let lifted = ran.value.data_part().shifted(1);
    prop_assert!(lifted.within(&checked.value.data_part()).unwrap());
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4000))]

    #[test]
    fn a_check_without_a_finding_means_a_run_without_a_finding(
        shape in shape(),
        given in choice(),
        more in choice(),
    ) {
        let program = program(&shape, 0);
        let value = if given.contains(&true) {
            names(&given)
        } else {
            name("a")
        };
        let its_type = value.sum(&names(&more)).shifted(1);
        // The given of a check is something of its type; a run on nothing is not one of the
        // runs it stands for.
        let other = nagelfluh_core::run::Given::Value(Value::known(name("b")));
        let checked = check(&program, &[other, of_type(its_type)]).unwrap();
        let ran = run(&program, &[Value::known(name("b")), Value::known(value.clone())]).unwrap();
        clean_check_means_clean_run(&checked, &ran)?;
    }
}

/// A tree: a leaf with one of the names, or a node of two trees.
#[derive(Clone, Debug)]
enum Tree {
    Leaf(usize),
    Node(Box<Tree>, Box<Tree>),
}

fn tree() -> impl Strategy<Value = Tree> {
    (0..3usize)
        .prop_map(Tree::Leaf)
        .prop_recursive(3, 8, 2, |inner| {
            (inner.clone(), inner)
                .prop_map(|(left, right)| Tree::Node(Box::new(left), Box::new(right)))
        })
}

fn tree_data(tree: &Tree) -> Data {
    match tree {
        Tree::Leaf(which) => name(["a", "b", "c"][*which]).boxed(label("leaf")),
        Tree::Node(left, right) => tree_data(left)
            .tuple(&tree_data(right))
            .unwrap()
            .boxed(label("node")),
    }
}

/// `μ T. leaf: (#a | #b | #c) | node: (T, T)`
fn tree_type() -> Data {
    let description = sum(
        boxed(Some("leaf"), constant(names(&[true, true, true]))),
        boxed(Some("node"), tuple(var(0), var(0))),
    );
    run(&recursive(description), &[]).unwrap().value.data_part()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4000))]

    /// The same for the fold of a recursive type, which a check folds as a type in one pass
    /// [24.12], [29.10].
    #[test]
    fn a_checked_fold_of_a_recursive_type_stands_for_every_tree(
        of_leaf in shape(),
        of_node in shape(),
        after in shape(),
        tree in tree(),
    ) {
        let leaves = names(&[true, true, true]).boxed(label("leaf"));
        let nodes = Data::anything().unwrap().boxed(label("node"));
        let function = sum(
            lambda(constant(leaves), program(&of_leaf, 1)),
            lambda(constant(nodes), program(&of_node, 1)),
        );
        let program = define(fold(function, var(0)), program(&after, 1));
        let value = tree_data(&tree);
        let other = nagelfluh_core::run::Given::Value(Value::known(name("b")));
        let checked = check(&program, &[other, of_type(tree_type().shifted(1))]).unwrap();
        let ran = run(&program, &[Value::known(name("b")), Value::known(value)]).unwrap();
        clean_check_means_clean_run(&checked, &ran)?;
    }
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 4000,
        max_global_rejects: 100_000,
        ..ProptestConfig::default()
    })]

    /// The same for a given that is a function: checked as some function of the type
    /// `from -> to` [23.5], run on a function that fits that type, fitted at it.
    #[test]
    fn a_check_on_some_function_of_a_type_stands_for_the_functions_of_it(
        shape in shape(),
        from in choice(),
        to in choice(),
        takes_more in choice(),
        gives in choice(),
        gives_what_it_is_given in any::<bool>(),
    ) {
        let (from, to) = (names(&from), names(&to));
        // A function of the type: on all of `from`, and maybe more; its result within `to`.
        let domain = from.sum(&names(&takes_more));
        let result = names(&gives).meet(&to).unwrap();
        let body = if gives_what_it_is_given {
            fit(var(0), constant(to.clone()))
        } else {
            constant(result)
        };
        // A given has the type it is given with: the function is fitted at it, and one that
        // does not fit, or is nothing there, is no function of the type.
        let fitted = fit(
            lambda(constant(domain), body),
            arrow(constant(from.clone()), constant(to.clone())),
        );
        let fitted = run(&fitted, &[]).unwrap();
        prop_assume!(fitted.findings.is_empty() && fitted.value.is_present().unwrap());
        let function = fitted.value;
        let its_type = arrow(constant(from.shifted(1)), constant(to.shifted(1)));
        let its_type = run(&its_type, &[]).unwrap().value;

        let program = program(&shape, 0);
        let other = nagelfluh_core::run::Given::Value(Value::known(name("b")));
        let checked =
            check(&program, &[other, nagelfluh_core::run::Given::Type(its_type)]).unwrap();
        let ran = run(&program, &[Value::known(name("b")), function]).unwrap();
        clean_check_means_clean_run(&checked, &ran)?;
    }
}

/// A given on every level up to `LEVELS`: a value, a type that holds it, a kind that holds
/// that type, and so on. Each is the names chosen so far, on its level.
const LEVELS: usize = 4;

fn tower() -> impl Strategy<Value = Vec<Data>> {
    prop::collection::vec(choice(), LEVELS).prop_map(|chosen| {
        let mut so_far = name("a");
        let mut levels = Vec::new();
        for (level, more) in chosen.iter().enumerate() {
            so_far = so_far.sum(&names(more));
            levels.push(so_far.shifted(i64::try_from(level).unwrap_or(0)));
        }
        levels
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4000))]

    /// The same on every level: a program run on the givens of one level, and checked with
    /// each given forgotten down to the one a level above it. Whatever fails on a level fails
    /// one level up.
    #[test]
    fn what_fails_on_a_level_fails_one_level_up(
        shape in shape(),
        level in 0..LEVELS - 1,
        given in tower(),
        other in tower(),
    ) {
        let program = program(&shape, 0).shifted(i64::try_from(level).unwrap_or(0));
        let known = |tower: &[Data]| Value::known(tower[level].clone());
        let forgotten = |tower: &[Data]| of_type(tower[level + 1].clone());
        let checked = check(&program, &[forgotten(&other), forgotten(&given)]).unwrap();
        let ran = run(&program, &[known(&other), known(&given)]).unwrap();
        clean_check_means_clean_run(&checked, &ran)?;
    }
}
