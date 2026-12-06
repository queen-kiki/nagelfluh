//! A check without a finding means a run without a finding (Lean: `check_sound`,
//! `check_result`), on random programs: whatever value of the given's type the program is run
//! on, it drops nothing when the check found nothing, and the checked value bounds the lift of
//! the run's.

mod support;

use nagelfluh_core::{
    data::Data,
    program::Program,
    run::{check, run},
    value::Value,
};
use proptest::prelude::*;
use support::{name, programs::*, sum_of};

/// A program over one given, written without counting binders.
#[derive(Clone, Debug)]
enum Shape {
    Given,
    /// The parameter of the nearest lambda; the given outside every lambda.
    Parameter,
    Constant(Vec<bool>),
    Sum(Box<Shape>, Box<Shape>),
    Tuple(Box<Shape>, Box<Shape>),
    Fit(Box<Shape>, Vec<bool>),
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
        Just(Shape::Parameter),
        choice().prop_map(Shape::Constant)
    ];
    leaf.prop_recursive(4, 24, 3, |inner| {
        let boxed = || inner.clone().prop_map(Box::new);
        prop_oneof![
            (boxed(), boxed()).prop_map(|(first, second)| Shape::Sum(first, second)),
            (boxed(), boxed()).prop_map(|(first, second)| Shape::Tuple(first, second)),
            (boxed(), choice()).prop_map(|(value, to)| Shape::Fit(value, to)),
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
        ]
    })
}

/// The program of a shape, `depth` lambdas in.
fn program(shape: &Shape, depth: usize) -> Program {
    let function =
        |domain: &[bool], body: &Shape| lambda(constant(names(domain)), program(body, depth + 1));
    match shape {
        Shape::Given => var(depth),
        Shape::Parameter => var(0),
        Shape::Constant(chosen) => constant(names(chosen)),
        Shape::Sum(first, second) => sum(program(first, depth), program(second, depth)),
        Shape::Tuple(first, second) => tuple(program(first, depth), program(second, depth)),
        Shape::Fit(value, to) => fit(program(value, depth), constant(names(to))),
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
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(2000))]

    #[test]
    fn a_check_without_a_finding_means_a_run_without_a_finding(
        shape in shape(),
        given in choice(),
        more in choice(),
    ) {
        let program = program(&shape, 0);
        let value = names(&given);
        let its_type = value.sum(&names(&more)).shifted(1);
        let checked = check(&program, &[of_type(its_type)]).unwrap();
        let ran = run(&program, &[Value::known(value)]).unwrap();
        if checked.findings.is_empty() {
            prop_assert_eq!(&ran.findings, &[]);
        }
        let lifted = ran.value.data_part().shifted(1);
        prop_assert!(lifted.within(&checked.value.data_part()).unwrap());
    }
}
