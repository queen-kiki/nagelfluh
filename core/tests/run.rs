//! Running and checking: the facts the Lean core proves about its evaluator
//! (`model/Core/Evaluator.lean`, `Check.lean`), on programs.

mod support;

use std::sync::Arc;

use nagelfluh_core::{
    data::Data,
    findings::FindingKind,
    program::{Place, Program, Written},
    run::{
        EvalError, Given, Outcome, Stop, check, check_seen, check_until, run, run_seen, run_until,
    },
    value::Value,
};
use support::{label, name, num, number, programs::*, sum_of, tuple_of};

fn kinds(outcome: &Outcome) -> Vec<FindingKind> {
    outcome
        .findings
        .iter()
        .map(|finding| finding.kind)
        .collect()
}

fn data(outcome: &Outcome) -> Data {
    assert!(
        !outcome.value.has_more_than_data(),
        "{:?} is not data",
        outcome.value
    );
    outcome.value.data_part()
}

fn same(found: &Data, expected: &Data) {
    assert!(
        found.same(expected).unwrap(),
        "{found:?} is not {expected:?}"
    );
}

fn text(text: &str) -> Data {
    Data::leaf(&nagelfluh_core::data::Leaf::new(
        nagelfluh_core::data::Token::text(text),
        0,
    ))
}

/// `(x :: T) => x`, with `T` on the level of `x`.
fn identity(on: Data) -> Program {
    lambda(constant(on), var(0))
}

#[test]
fn the_identity_on_a_type_keeps_data_of_that_type() {
    let fruit = sum_of(&[name("banana"), name("apple")]);
    let ran = run(&apply(identity(fruit), constant(name("apple"))), &[]).unwrap();
    assert_eq!(kinds(&ran), []);
    same(&data(&ran), &name("apple"));
}

#[test]
fn data_given_to_a_function_that_wants_other_data_is_dropped() {
    let fruit = sum_of(&[name("banana"), name("apple")]);
    let ran = run(&apply(identity(fruit), constant(number(3.0))), &[]).unwrap();
    assert_eq!(kinds(&ran), [FindingKind::ArgumentDropped]);
    assert!(data(&ran).holds_nothing().unwrap());
}

#[test]
fn a_part_that_fits_is_kept_and_the_rest_dropped() {
    let fruit = sum_of(&[name("banana"), name("apple")]);
    let given = sum_of(&[name("apple"), name("stone")]);
    let ran = run(&apply(identity(fruit), constant(given)), &[]).unwrap();
    assert_eq!(kinds(&ran), [FindingKind::ArgumentDropped]);
    same(&data(&ran), &name("apple"));
}

#[test]
fn alternatives_of_functions_take_what_any_of_them_takes() {
    let on_text = lambda(constant(text("x")), constant(number(1.0)));
    let on_three = lambda(constant(number(3.0)), constant(text("a")));
    let ran = run(&apply(sum(on_text, on_three), constant(number(3.0))), &[]).unwrap();
    assert_eq!(kinds(&ran), []);
    same(&data(&ran), &text("a"));
}

#[test]
fn nothing_applied_is_nothing() {
    let ran = run(&apply(constant(Data::nothing()), constant(name("a"))), &[]).unwrap();
    assert_eq!(kinds(&ran), [FindingKind::Nothing]);
    assert!(data(&ran).holds_nothing().unwrap());
}

/// Data is a constant: applied, it gives itself, and that is said once.
#[test]
fn data_applied_gives_itself() {
    let ran = run(&apply(constant(name("f")), constant(name("a"))), &[]).unwrap();
    assert_eq!(kinds(&ran), [FindingKind::AppliesConstant]);
    same(&data(&ran), &name("f"));
}

/// A constant given nothing gives nothing: what fails stays failed.
#[test]
fn a_constant_given_nothing_is_nothing() {
    let ran = run(&apply(constant(name("f")), constant(Data::nothing())), &[]).unwrap();
    assert!(kinds(&ran).contains(&FindingKind::Nothing));
    assert!(data(&ran).holds_nothing().unwrap());
}

#[test]
fn a_function_given_where_data_is_wanted_is_dropped() {
    let takes_data = identity(name("a"));
    let ran = run(&apply(takes_data, identity(name("b"))), &[]).unwrap();
    assert_eq!(kinds(&ran), [FindingKind::ArgumentDropped]);
}

/// Each part of a pair is given the whole argument: `(f, g) z = (f z, g z)`.
#[test]
fn a_pair_of_functions_gives_each_the_argument() {
    let pair = tuple(
        identity(name("a")),
        lambda(constant(name("a")), constant(name("b"))),
    );
    let ran = run(&apply(pair, constant(name("a"))), &[]).unwrap();
    assert_eq!(kinds(&ran), []);
    same(&data(&ran), &name("a").tuple(&name("b")).unwrap());
}

#[test]
fn a_function_fitted_at_an_arrow_is_tested_there() {
    let to_b = lambda(constant(name("a")), constant(name("b")));
    let a_to_b = arrow(constant(name("a")), constant(name("b")));
    let a_to_c = arrow(constant(name("a")), constant(name("c")));
    let kept = run(&apply(fit(to_b.clone(), a_to_b), constant(name("a"))), &[]).unwrap();
    assert_eq!(kinds(&kept), []);
    same(&data(&kept), &name("b"));
    // A result of the wrong type is found where the function is given the type, and there only.
    let fitted = run(&fit(to_b.clone(), a_to_c.clone()), &[]).unwrap();
    assert_eq!(kinds(&fitted), [FindingKind::DoesNotFit]);
    let dropped = run(&apply(fit(to_b, a_to_c), constant(name("a"))), &[]).unwrap();
    assert_eq!(kinds(&dropped), [FindingKind::DoesNotFit]);
    // The function stays what it is.
    same(&data(&dropped), &name("b"));
}

#[test]
fn a_record_holds_a_function_and_gives_it_back() {
    let record = tuple(
        boxed(Some("f"), identity(name("a"))),
        boxed(Some("x"), constant(name("a"))),
    );
    let program = apply(get("f", record.clone()), get("x", record));
    let ran = run(&program, &[]).unwrap();
    assert_eq!(kinds(&ran), []);
    same(&data(&ran), &name("a"));
}

#[test]
fn reading_a_label_a_tuple_does_not_have_is_a_finding() {
    let ran = run(&get("y", boxed(Some("x"), constant(name("a")))), &[]).unwrap();
    assert_eq!(kinds(&ran), [FindingKind::NoSuchBox]);
}

#[test]
fn the_identity_checked_once_holds_for_every_value_of_the_type() {
    let fruit = sum_of(&[name("banana"), name("apple")]);
    let program = apply(identity(fruit.clone()), var(0));
    let checked = check(&program, &[of_type(fruit.shifted(1))]).unwrap();
    assert_eq!(kinds(&checked), []);
    same(&data(&checked), &fruit.shifted(1));
    let ran = run(&program, &[Value::known(name("apple"))]).unwrap();
    assert_eq!(kinds(&ran), []);
}

#[test]
fn a_check_finds_the_value_that_may_not_fit() {
    let fruit = sum_of(&[name("banana"), name("apple")]);
    let wider = fruit.sum(&name("stone"));
    let checked = check(
        &apply(identity(fruit), var(0)),
        &[of_type(wider.shifted(1))],
    )
    .unwrap();
    assert_eq!(kinds(&checked), [FindingKind::ArgumentDropped]);
}

#[test]
fn a_check_does_not_trust_a_type_it_does_not_know_exactly() {
    let takes_the_given = lambda(var(0), var(0));
    let checked = check(
        &apply(takes_the_given, constant(name("a"))),
        &[of_type(name("a").shifted(1))],
    )
    .unwrap();
    assert_eq!(kinds(&checked), [FindingKind::ArgumentDropped]);
}

#[test]
fn an_unknown_function_is_checked_by_its_arrow_type() {
    let num_to_num = arrow(constant(num(1).shifted(-1)), constant(num(1).shifted(-1)));
    let program = apply(fit(var(0), num_to_num), constant(number(3.0)));
    let double = identity(num(1).shifted(-1));
    let ran = run(&program, &[run(&double, &[]).unwrap().value]).unwrap();
    assert_eq!(kinds(&ran), []);
    same(&data(&ran), &number(3.0));
}

#[test]
fn a_run_type_is_written_with_many() {
    let fruit = sum_of(&[name("banana"), name("apple")]);
    let blender = lambda(many(constant(fruit)), boxed(Some("smoothie"), var(0)));
    let recipe = tuple_of(&[name("banana"), name("apple"), name("apple")]);
    let ran = run(&apply(blender, constant(recipe.clone())), &[]).unwrap();
    assert_eq!(kinds(&ran), []);
    same(&data(&ran), &recipe.boxed(label("smoothie")));
}

/// The example of the README: two blenders, one of which takes concrete.
#[test]
fn hello_world() {
    let fruit = sum_of(&[
        name("banana"),
        name("apple"),
        name("berry"),
        name("watermelon"),
    ]);
    let blendable = fruit.sum(&name("chocolate"));
    let concrete = name("reinforced_concrete");
    let recipes = tuple_of(&[
        sum_of(&[name("banana"), name("apple")]),
        sum_of(&[name("berry"), name("chocolate"), concrete.clone()]),
    ]);
    let smoothie = || boxed(Some("smoothie"), var(0));
    let blender = lambda(many(constant(blendable.clone())), smoothie());
    let omni_blender = lambda(many(constant(blendable.sum(&concrete))), smoothie());
    let ran = run(
        &apply(sum(blender, omni_blender), constant(recipes.clone())),
        &[],
    )
    .unwrap();
    assert_eq!(kinds(&ran), []);
    same(&data(&ran), &recipes.boxed(label("smoothie")));
    let only_blender = lambda(many(constant(blendable)), smoothie());
    let ran = run(&apply(only_blender, constant(recipes)), &[]).unwrap();
    assert_eq!(kinds(&ran), [FindingKind::ArgumentDropped]);
    let kept = tuple_of(&[
        sum_of(&[name("banana"), name("apple")]),
        sum_of(&[name("berry"), name("chocolate")]),
    ]);
    same(&data(&ran), &kept.boxed(label("smoothie")));
}

/// `μ T. #leaf | {T, T}`
fn tree() -> Program {
    recursive(sum(
        constant(name("leaf")),
        boxed(None, tuple(var(0), var(0))),
    ))
}

fn a_tree() -> Data {
    let pair = tuple_of(&[name("leaf"), name("leaf")]).boxed(None);
    tuple_of(&[name("leaf"), pair]).boxed(None)
}

#[test]
fn a_recursive_type_takes_its_trees() {
    let program = apply(lambda(tree(), var(0)), constant(a_tree()));
    let ran = run(&program, &[]).unwrap();
    assert_eq!(kinds(&ran), []);
    same(&data(&ran), &a_tree());
    let not_a_tree = apply(lambda(tree(), var(0)), constant(name("leaf").boxed(None)));
    assert_eq!(
        kinds(&run(&not_a_tree, &[]).unwrap()),
        [FindingKind::ArgumentDropped]
    );
}

#[test]
fn fold_replaces_every_box_innermost_first() {
    let any_box = Data::anything().unwrap().boxed(None);
    let open = lambda(constant(any_box), unbox(None, var(0)));
    let ran = run(&fold(open, constant(a_tree())), &[]).unwrap();
    assert_eq!(kinds(&ran), []);
    same(
        &data(&ran),
        &tuple_of(&[name("leaf"), name("leaf"), name("leaf")]),
    );
}

#[test]
fn the_fold_of_a_recursive_type_is_what_the_function_gives_for_its_boxes() {
    let any_box = Data::anything().unwrap().boxed(None);
    let to_node = lambda(constant(any_box), constant(name("node")));
    let program = fold(to_node, var(0));
    let tree_type = run(&tree(), &[]).unwrap().value.data_part();
    let checked = check(&program, &[of_type(tree_type.shifted(1))]).unwrap();
    assert_eq!(kinds(&checked), []);
    same(
        &data(&checked),
        &sum_of(&[name("leaf"), name("node")]).shifted(1),
    );
    assert!(checked.value.is_present().unwrap());
    let ran = run(&program, &[Value::known(a_tree())]).unwrap();
    assert_eq!(kinds(&ran), []);
    same(&data(&ran), &name("node"));
}

/// [29.10]
#[test]
fn the_fold_of_a_type_by_a_function_that_gives_nothing_may_be_nothing() {
    let any_box = Data::anything().unwrap().boxed(None);
    let to_nothing = lambda(constant(any_box), constant(Data::nothing()));
    let tree_type = run(&tree(), &[]).unwrap().value.data_part();
    let checked = check(&fold(to_nothing, var(0)), &[of_type(tree_type.shifted(1))]).unwrap();
    assert!(!checked.value.is_present().unwrap());
}

/// A fold is typed in one pass, by what its function gives on all it takes: also one whose
/// result grows with every layer.
#[test]
fn a_fold_whose_result_grows_is_typed_in_one_pass() {
    let any_box = Data::anything().unwrap().boxed(None);
    let tree_type = run(&tree(), &[]).unwrap().value.data_part();
    let open = lambda(constant(any_box.clone()), unbox(None, var(0)));
    let wrap = lambda(constant(any_box), boxed(Some("l"), var(0)));
    let started = std::time::Instant::now();
    for function in [open, wrap] {
        let checked = check(&fold(function, var(0)), &[of_type(tree_type.shifted(1))]).unwrap();
        assert_eq!(kinds(&checked), []);
    }
    assert!(started.elapsed().as_secs() < 5);
}

/// A fold inside the function of a fold, over what a box of a recursive type holds: the inner
/// fold's result stands in a run of the outer one, and is worked out there, not later.
#[test]
fn a_fold_in_the_function_of_a_fold_checks() {
    let any_box = Data::anything().unwrap().boxed(None);
    let inner = fold(
        lambda(constant(any_box.clone()), unbox(None, var(0))),
        unbox(None, var(0)),
    );
    let tree_type = run(&tree(), &[]).unwrap().value.data_part();
    let program = fold(lambda(constant(any_box), inner), var(0));
    assert!(check(&program, &[of_type(tree_type.shifted(1))]).is_ok());
}

#[test]
fn a_meet_asks_and_drops_nothing_where_an_ascription_claims() {
    let both = sum_of(&[name("a"), name("b")]);
    let meet = Program::Meet(
        Arc::new(constant(both.clone())),
        Arc::new(constant(name("a"))),
    );
    let ran = run(&meet, &[]).unwrap();
    assert_eq!(kinds(&ran), []);
    same(&data(&ran), &name("a"));
    let ran = run(&fit(constant(both), constant(name("a"))), &[]).unwrap();
    assert_eq!(kinds(&ran), [FindingKind::DoesNotFit]);
    same(&data(&ran), &name("a"));
}

#[test]
fn a_function_of_two_arguments_checks_on_an_input() {
    let fruit = sum_of(&[name("banana"), name("apple")]);
    let first = lambda(
        constant(fruit.clone()),
        lambda(constant(fruit.clone()), tuple(var(1), var(0))),
    );
    let program = apply(apply(first, var(0)), constant(name("apple")));
    let checked = check(&program, &[of_type(fruit.shifted(1))]).unwrap();
    assert_eq!(kinds(&checked), []);
}

#[test]
fn a_check_keeps_a_given_value_known_and_forgets_a_given_type() {
    let program = identity_applied_to_the_given();
    let known = check(&program, &[Given::Value(Value::known(name("a")))]).unwrap();
    assert!(known.value.is_known());
    same(&data(&known), &name("a").shifted(1));
    let forgotten = check(&program, &[of_type(name("a").shifted(1))]).unwrap();
    assert!(!forgotten.value.is_known());
}

fn identity_applied_to_the_given() -> Program {
    apply(identity(name("a")), var(0))
}

#[test]
fn the_value_at_each_place_is_seen_and_a_function_is_looked_into() {
    let at = |place: u32, program: Program| Program::At(Written(Place(place)), Arc::new(program));
    let function = lambda(constant(name("a")), at(1, var(0)));
    let program = define(at(0, function), constant(name("b")));
    let (ran, seen) = run_seen(&program, &[]).unwrap();
    assert_eq!(kinds(&ran), []);
    assert!(seen.contains_key(&Place(0)) && !seen.contains_key(&Place(1)));
    let (checked, seen) = check_seen(&program, &[]).unwrap();
    assert_eq!(kinds(&checked), []);
    let inside = seen.get(&Place(1)).expect("the body is looked into");
    assert!(!inside.is_known());
    same(&inside.data_part(), &name("a").shifted(1));
}

#[test]
fn a_program_without_places_finds_at_the_place_around_it() {
    let at = |place: u32, program: Program| Program::At(Written(Place(place)), Arc::new(program));
    let wrong = apply(identity(name("a")), constant(name("b")));
    let inner = at(0, at(1, wrong));
    let ran = run(&inner, &[]).unwrap();
    assert_eq!(ran.findings[0].place, Some(Place(1)));
    let Program::At(place, inside) = &inner else {
        unreachable!()
    };
    let stripped = Program::At(*place, Arc::new(inside.without_places()));
    let ran = run(&stripped, &[]).unwrap();
    assert_eq!(ran.findings[0].place, Some(Place(0)));
}

#[test]
fn a_program_raised_reads_the_same_variables_past_new_binders() {
    let body = tuple(var(0), var(1));
    let inside = define(constant(name("x")), body.raised(1, 1));
    let ran = run(
        &inside,
        &[Value::known(name("far")), Value::known(name("new"))],
    )
    .unwrap();
    same(&data(&ran), &tuple_of(&[name("x"), name("far")]));
}

/// [22.11]
#[test]
fn a_record_with_a_part_that_is_nothing_is_nothing() {
    let function = identity(name("a"));
    let built = run(&tuple(constant(Data::nothing()), function.clone()), &[]).unwrap();
    assert!(built.value.is_absent().unwrap());
    let record = tuple(constant(name("x")), function);
    let takes_another = tuple(
        constant(name("y")),
        arrow(constant(name("a")), constant(name("a"))),
    );
    let asked = Program::Meet(Arc::new(record.clone()), Arc::new(takes_another));
    let fitted = run(&asked, &[]).unwrap();
    assert_eq!(kinds(&fitted), [FindingKind::Nothing]);
    assert!(fitted.value.is_absent().unwrap());
    let takes_it = tuple(
        constant(name("x")),
        arrow(constant(name("a")), constant(name("a"))),
    );
    let kept = run(&Program::Meet(Arc::new(record), Arc::new(takes_it)), &[]).unwrap();
    assert!(!kept.value.is_absent().unwrap());
}

/// [23.8], [23.4]
#[test]
fn a_function_fits_a_function_type_when_it_takes_all_the_type_takes() {
    let both = sum_of(&[name("a"), name("b")]);
    let given_to = |asks: Data| lambda(arrow(constant(asks), constant(both.clone())), var(0));
    let on_a = identity(name("a"));
    // One that takes less does not fit, and is given as it is.
    let narrow = run(&apply(given_to(both.clone()), on_a.clone()), &[]).unwrap();
    assert_eq!(kinds(&narrow), [FindingKind::ArgumentDropped]);
    same(&narrow.value.domain().unwrap().data_part(), &name("a"));
    // One that shares nothing with the type is nothing.
    let apart = run(&apply(given_to(name("b")), on_a.clone()), &[]).unwrap();
    assert_eq!(kinds(&apart), [FindingKind::ArgumentDropped]);
    assert!(apart.value.is_absent().unwrap());
    let enough = run(&apply(given_to(name("a")), identity(both.clone())), &[]).unwrap();
    assert_eq!(kinds(&enough), []);
    assert!(!enough.value.is_absent().unwrap());
    let together = apply(given_to(both.clone()), sum(on_a, identity(name("b"))));
    let called = run(&apply(together, constant(name("a"))), &[]).unwrap();
    assert_eq!(kinds(&called), []);
    same(&data(&called), &name("a"));
}

/// `count` definitions of a name, each a step or two: a program that takes a while.
fn long_program(count: usize) -> Program {
    (0..count).fold(Program::Variable(0), |body, _| Program::Define {
        name: Written("x".into()),
        value: Arc::new(Program::Constant(name("a"))),
        body: Arc::new(body),
    })
}

#[test]
fn a_stopped_run_ends_with_stopped() {
    let stop = Stop::new();
    stop.stop();
    let program = long_program(10_000);
    assert_eq!(run_until(&program, &[], &stop), Err(EvalError::Stopped));
    assert_eq!(check_until(&program, &[], &stop), Err(EvalError::Stopped));
}

#[test]
fn a_run_nobody_stops_ends_as_it_would() {
    let program = long_program(10_000);
    let stopped = run_until(&program, &[], &Stop::new()).unwrap();
    assert_eq!(stopped, run(&program, &[]).unwrap());
}
