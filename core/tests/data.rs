//! The data algebra against the set model, and the facts about types the model cannot list.

mod support;

use std::collections::BTreeSet;

use nagelfluh_core::data::{Atom, Data, DataError, Leaf, Token, Tuple};
use proptest::prelude::*;
use support::{label, leaves_on, model, name, name_on, of_model, sum_of, tuple_of, tuples};

proptest! {
    #[test]
    fn data_of_tuples_lists_them(tuples in tuples()) {
        prop_assert_eq!(model(&of_model(&tuples)), tuples);
    }

    /// [1.7]
    #[test]
    fn sum_is_union(a in tuples(), b in tuples()) {
        let expected: BTreeSet<Tuple> = a.union(&b).cloned().collect();
        prop_assert_eq!(model(&of_model(&a).sum(&of_model(&b))), expected);
    }

    /// [1.8]
    #[test]
    fn meet_is_intersection(a in tuples(), b in tuples()) {
        let expected: BTreeSet<Tuple> = a.intersection(&b).cloned().collect();
        prop_assert_eq!(model(&of_model(&a).meet(&of_model(&b)).unwrap()), expected);
    }

    /// [1.9]
    #[test]
    fn tuple_is_every_concatenation(a in tuples(), b in tuples()) {
        let joined = a.iter().flat_map(|first| b.iter().map(move |second| [first.as_slice(), second].concat()));
        let expected: BTreeSet<Tuple> = joined.collect();
        prop_assert_eq!(model(&of_model(&a).tuple(&of_model(&b)).unwrap()), expected);
    }

    /// [1.10]
    #[test]
    fn within_is_subset(a in tuples(), b in tuples()) {
        prop_assert_eq!(of_model(&a).within(&of_model(&b)).unwrap(), a.is_subset(&b));
    }

    /// [1.5]
    #[test]
    fn nothing_is_the_empty_set(a in tuples()) {
        prop_assert_eq!(of_model(&a).holds_nothing().unwrap(), a.is_empty());
    }

    /// [8.1]
    #[test]
    fn a_box_is_one_box_around_each_tuple(a in tuples()) {
        let expected: BTreeSet<Tuple> = a.iter().map(|tuple| vec![Atom::Box(label("l"), tuple.clone().into())]).collect();
        let boxed = of_model(&a).boxed(label("l"));
        prop_assert_eq!(model(&boxed), expected);
        prop_assert_eq!(model(&boxed.unboxed(&label("l")).unwrap()), a);
    }

    /// [10.5]
    #[test]
    fn everything_is_within_any(a in tuples()) {
        prop_assert!(of_model(&a).within(&Data::anything().unwrap()).unwrap());
    }

    /// [5.6]
    #[test]
    fn moving_levels_and_back_changes_nothing(a in tuples(), by in -2..3i64) {
        let data = of_model(&a);
        prop_assert_eq!(model(&data.shifted(by).shifted(-by)), a);
    }
}

#[test]
fn a_run_type_holds_every_run_of_its_atoms() {
    let fruit = sum_of(&[name("banana"), name("apple")]);
    let runs = fruit.many().unwrap();
    assert!(Data::unit().within(&runs).unwrap());
    assert!(
        tuple_of(&[name("apple"), name("banana"), name("apple")])
            .within(&runs)
            .unwrap()
    );
    assert!(
        !tuple_of(&[name("apple"), name("cherry")])
            .within(&runs)
            .unwrap()
    );
}

#[test]
fn a_run_of_tuples_is_not_a_type() {
    let pair = tuple_of(&[name("a"), name("b")]);
    assert_eq!(pair.many(), Err(DataError::ManyOfTuples));
}

#[test]
fn a_base_type_holds_its_leaves_on_its_level() {
    assert!(name("x").shifted(1).within(&leaves_on(1)).unwrap());
    assert!(name_on("y", 1).within(&leaves_on(1)).unwrap());
    assert!(!name("x").within(&leaves_on(1)).unwrap());
    assert!(!name_on("x", 2).within(&leaves_on(1)).unwrap());
    assert!(!name_on("x", 1).boxed(None).within(&leaves_on(1)).unwrap());
}

#[test]
fn two_run_types_share_the_runs_of_what_their_atoms_share() {
    let ab = sum_of(&[name("a"), name("b")]).many().unwrap();
    let bc = sum_of(&[name("b"), name("c")]).many().unwrap();
    let shared = ab.meet(&bc).unwrap();
    assert!(shared.same(&name("b").many().unwrap()).unwrap());
}

#[test]
fn a_tuple_type_meets_a_run_type() {
    let pair = tuple_of(&[leaves_on(1), leaves_on(1)]);
    let runs = leaves_on(1).many().unwrap();
    assert!(pair.meet(&runs).unwrap().same(&pair).unwrap());
    assert!(pair.within(&runs).unwrap());
    assert!(!runs.within(&pair).unwrap());
}

/// `μ T. #leaf | {T, T}`
fn tree() -> Data {
    let (variable, itself) = Data::variable();
    let node = tuple_of(&[itself.clone(), itself]).boxed(None);
    Data::recursive(variable, &name("leaf").sum(&node)).unwrap()
}

fn leaf() -> Atom {
    Atom::Leaf(Leaf::new(Token::name("leaf"), 0))
}

#[test]
fn a_recursive_type_holds_its_finite_trees() {
    let small = vec![Atom::Box(
        None,
        vec![leaf(), Atom::Box(None, vec![leaf(), leaf()].into())].into(),
    )];
    assert!(tree().holds(&small).unwrap());
    assert!(
        !tree()
            .holds(&[Atom::Box(None, vec![leaf()].into())])
            .unwrap()
    );
    assert!(!tree().holds(&[leaf(), leaf()]).unwrap());
}

#[test]
fn a_recursive_type_is_within_itself_and_within_atom() {
    assert!(tree().within(&tree()).unwrap());
    assert!(tree().within(&Data::atom().unwrap()).unwrap());
    assert!(tree().within(&Data::atom_on(0).unwrap()).unwrap());
    assert!(!tree().within(&Data::atom_on(1).unwrap()).unwrap());
}

#[test]
fn a_recursive_type_without_a_first_tree_holds_nothing() {
    let (variable, itself) = Data::variable();
    let endless = Data::recursive(variable, &itself.boxed(None)).unwrap();
    assert!(endless.holds_nothing().unwrap());
    assert!(!tree().holds_nothing().unwrap());
}

#[test]
fn a_recursive_type_must_name_itself_inside_a_box() {
    let (variable, itself) = Data::variable();
    assert_eq!(
        Data::recursive(variable, &name("a").sum(&itself)),
        Err(DataError::Unguarded)
    );
}

#[test]
fn what_two_recursive_types_share_is_worked_out_when_looked_at() {
    let shared = tree().meet(&Data::atom().unwrap()).unwrap();
    assert!(shared.same(&tree()).unwrap());
    let small = vec![Atom::Box(None, vec![leaf(), leaf()].into())];
    assert!(shared.holds(&small).unwrap());
}

#[test]
fn a_label_selects_what_its_boxes_hold() {
    let record = tuple_of(&[name("a").boxed(label("x")), name("b").boxed(label("y"))]);
    assert!(record.got(&label("x")).unwrap().same(&name("a")).unwrap());
    assert!(record.got(&label("z")).unwrap().holds_nothing().unwrap());
    assert!(
        record
            .projected(1)
            .unwrap()
            .same(&name("b").boxed(label("y")))
            .unwrap()
    );
}

#[test]
fn the_types_known_by_a_name_print_by_it_and_keep_it_as_the_laws_say() {
    let any = Data::anything().unwrap();
    assert_eq!(any.to_string(), "Atom*");
    assert_eq!(any.shifted(1).to_string(), "Atom*");
    assert_eq!(Data::atom().unwrap().many().unwrap().to_string(), "Atom*");
    assert_eq!(Data::atom_on(1).unwrap().shifted(1).to_string(), "Atom@2");
    assert!(any.is_anything().unwrap());
    assert!(!name("a").is_anything().unwrap());
}

#[test]
fn whole_levels_of_atoms_print_by_their_name_inside_tuples_and_sums() {
    let atoms = Data::atom_on(1).unwrap();
    let pair = name("a").tuple(&atoms).unwrap();
    assert_eq!(pair.to_string(), "#a, Atom@1");
    let boxed = name("c").boxed(label("x"));
    let either = atoms.sum(&Data::atom_on(2).unwrap()).sum(&boxed);
    assert_eq!(
        name("a").tuple(&either).unwrap().to_string(),
        "#a, (Atom@1 | Atom@2 | x: #c)"
    );
}

#[test]
fn a_recursive_type_prints_as_it_is_described() {
    let (variable, itself) = Data::variable();
    let description = name("leaf").sum(&itself.boxed(label("node")));
    let tree = Data::recursive(variable, &description).unwrap();
    assert_eq!(tree.to_string(), "μ T. #leaf | node: T");
    assert_eq!(tree.shifted(1).to_string(), "μ T. #leaf@1 | node: T");
}

#[test]
fn simplified_data_holds_the_same_tuples_without_an_alternative_another_holds() {
    let narrow = tuple_of(&[name("a"), name("b")]);
    let wide = tuple_of(&[sum_of(&[name("a"), name("c")]), name("b")]);
    let both = narrow.sum(&wide).boxed(label("l"));
    let simplified = both.simplified().unwrap();
    assert!(simplified.same(&both).unwrap());
    assert_eq!(simplified.to_string(), "l: ((#a | #c), #b)");
}

/// Data nested this deep is built, compared, asked and dropped without overflowing the stack.
const DEEP: usize = 100_000;

#[test]
fn deeply_nested_data_is_built_asked_and_dropped() {
    let deep = (0..DEEP).fold(Data::unit(), |inside, _| inside.boxed(label("s")));
    assert!(!deep.holds_nothing().unwrap());
    assert!(deep.within(&Data::anything().unwrap()).unwrap());
    assert!(deep.meet(&Data::anything().unwrap()).unwrap() == deep);
    assert!(deep.sum(&Data::nothing()) == deep);
}

/// `within` is exact [18.3], also where no one alternative of the wider type covers an
/// alternative of the narrower: a run is the empty tuple or an atom and a run.
#[test]
fn within_is_decided_where_several_alternatives_cover_together() {
    let x = name("x");
    let runs = x.many().unwrap();
    let unrolled = Data::unit().sum(&tuple_of(&[x.clone(), runs.clone()]));
    assert!(runs.within(&unrolled).unwrap());
    assert!(unrolled.within(&runs).unwrap());
    let at_least_one = tuple_of(&[x.clone(), runs.clone()]);
    assert!(!runs.within(&at_least_one).unwrap());
    assert!(at_least_one.within(&runs).unwrap());
    // Runs of either, as runs of one and then of the other, and so on, are not all of them.
    let y = name("y");
    let either = x.sum(&y).many().unwrap();
    let ordered = tuple_of(&[runs.clone(), y.many().unwrap()]);
    assert!(ordered.within(&either).unwrap());
    assert!(!either.within(&ordered).unwrap());
}

/// Five places of two atoms each are within their thirty-two tuples written out.
#[test]
fn within_is_decided_past_what_taking_apart_shows() {
    let either = name("x").sum(&name("y"));
    let five = tuple_of(&[
        either.clone(),
        either.clone(),
        either.clone(),
        either.clone(),
        either,
    ]);
    let mut written_out = Data::nothing();
    for bits in 0..32u32 {
        let atoms: Vec<Data> = (0..5)
            .map(|place| name(if bits >> place & 1 == 0 { "x" } else { "y" }))
            .collect();
        written_out = written_out.sum(&tuple_of(&atoms));
    }
    assert!(five.within(&written_out).unwrap());
    assert!(written_out.within(&five).unwrap());
}

/// What boxes hold is decided the same way: a box of a run against boxes written apart.
#[test]
fn within_is_decided_inside_boxes() {
    let x = name("x");
    let runs = x.many().unwrap();
    let unrolled = Data::unit().sum(&tuple_of(&[x, runs.clone()]));
    let boxed = runs.boxed(label("l"));
    let apart = Data::unit()
        .boxed(label("l"))
        .sum(&unrolled.boxed(label("l")));
    assert!(boxed.within(&apart).unwrap());
    assert!(apart.within(&boxed).unwrap());
    assert!(!boxed.within(&Data::unit().boxed(label("l"))).unwrap());
    // A recursive type against itself unrolled once.
    assert!(tree().within(&tree().sum(&name("z"))).unwrap());
    assert!(!tree().sum(&name("z")).within(&tree()).unwrap());
}

proptest! {
    /// What two sets share is within each, and each is within their sum; `within` passes on.
    #[test]
    fn within_agrees_with_meet_and_sum(a in tuples(), b in tuples(), c in tuples()) {
        let (a, b, c) = (of_model(&a), of_model(&b), of_model(&c));
        let runs = |data: &Data| data.sum(&name("x").many().unwrap());
        let (a, b) = (runs(&a), b.sum(&tuple_of(&[name("y"), name("x").many().unwrap()])));
        prop_assert!(a.meet(&b).unwrap().within(&a).unwrap());
        prop_assert!(a.meet(&b).unwrap().within(&b).unwrap());
        prop_assert!(a.within(&a.sum(&c)).unwrap());
        if a.within(&b).unwrap() && b.within(&c).unwrap() {
            prop_assert!(a.within(&c).unwrap());
        }
    }
}

/// Data nested many boxes deep asks about what the same boxes hold again and again; `within`
/// and `&` answer each such question once, so their work does not double with every layer.
#[test]
fn within_and_meet_of_deeply_nested_data_keep_step_with_its_size() {
    let mut narrow = name("a");
    let mut wide = sum_of(&[name("a"), name("b")]);
    for _ in 0..40 {
        narrow = sum_of(&[name("a"), tuple_of(&[narrow.clone(), narrow]).boxed(None)]);
        wide = sum_of(&[
            name("a"),
            name("b"),
            tuple_of(&[wide.clone(), wide]).boxed(None),
        ]);
    }
    let started = std::time::Instant::now();
    assert!(narrow.within(&wide).unwrap());
    assert!(!wide.within(&narrow).unwrap());
    assert!(narrow.meet(&wide).unwrap().same(&narrow).unwrap());
    assert!(started.elapsed().as_secs() < 5);
}
