# Nagelfluh: language specification

Rule numbers in brackets refer to the appendix.

## 1. Terms and their meaning

An **atom** is one of:

- a name at a level, `x@n` (`n` a natural number),
- a box `{w}` around a tuple `w`,
- a step `[u1 .. uk] => b`: a finite list of input tuples and one output tuple.

A **tuple** is a finite sequence of atoms. A **term** denotes a set of tuples. Two terms are equal exactly when they denote the same set [1.1].

| term | its tuples |
|---|---|
| `!` | none |
| `()` | the empty tuple only |
| `x@n` | the one-atom tuple `x@n` |
| `a \| b` | the tuples of `a` and the tuples of `b` |
| `a, b` | every `u v` (concatenation) with `u` from `a` and `v` from `b` |
| `{a}` | the one-atom tuple `{u}` for each tuple `u` of `a` |
| `l: e` | the same as `{l@n, e}`; the label is a name at a level |
| `lift a` | section 4 |
| `t.i`, `t.l` | section 8 |
| `F X`, `(x :: D) => e` | section 9 |
| `Univ n` | section 7 |

Tuples are flat: `a, b` adds no atom of its own.

## 2. Algebra of tuples and sums

```
(a, b), c = a, (b, c)          [2.1]
a, () = a        (), a = a     [2.2]
a, ! = !         !, a = !      [2.3]
(a | b) | c = a | (b | c)      [2.4]
a | b = b | a                  [2.5]
a | ! = a        a | a = a     [2.6]
a, (b | c) = (a, b) | (a, c)   [2.7]
(a | b), c = (a, c) | (b, c)   [2.8]
```

## 3. The order "within"

`a within b` holds when every tuple of `a` is a tuple of `b`.

```
a within b   iff   a | b = b                            [3.1]
a within a                                              [3.2]
a within b, b within c   =>   a within c                [3.3]
a within b, b within a   =>   a = b                     [3.4]
! within a                                              [3.5]
a within a | b        b within a | b                    [3.6]
a | b within c   iff   a within c and b within c        [3.7]
a within A, b within B   =>   a, b within A, B          [3.8]
a within A, b within B   =>   a | b within A | B        [3.9]
```

## 4. Levels and `lift`

`lift a` raises the level of every name in every tuple of `a` by one, at any depth (inside boxes, inside the inputs and outputs of steps). Lifting a tuple is injective [4.1].

```
lift (a | b) = lift a | lift b        [4.2]
lift (a, b)  = lift a, lift b         [4.3]
lift () = ()       lift ! = !         [4.4]
lift x@n = x@(n+1)                    [4.5]
lift {a} = {lift a}                   [4.6]
lift a within lift b  iff  a within b [4.7]
```

## 5. Typing

```
e :: T    means    lift e within T                      [5.1]
```

```
a :: A, b :: B   =>   a, b :: A, B                      [5.2]
a | b :: T   iff   a :: T and b :: T                    [5.3]
() :: ()                                                [5.4]
! :: T                    for every T                   [5.5]
x :: lift A   iff   x within A                          [5.6]
e :: T, T within T'   =>   e :: T'                      [5.7]
e :: T, e' within e   =>   e' :: T                      [5.8]
x@n :: x@(n+1)                                          [5.9]
x@n :: x@n                does not hold                 [5.10]
```

A **base type** `P@n`, for a property `P` of names, is the set of atoms `x@(n+1)` with `P x`.

```
x@n :: P@n   iff   P x                                  [5.11]
```

Example: with names `t`, `f`, the type `lift (t@0 | f@0)` equals `t@1 | f@1`, and it is not equal to `t@0 | f@0` [5.12].

## 6. Boxes and labels

```
{a | b} = {a} | {b}         {!} = !                     [6.1]
{a} within {b}   iff   a within b                       [6.2]
{a} :: {A}       iff   a :: A                           [6.3]
l@n: (a | b) = (l@n: a) | (l@n: b)                      [6.4]
e :: T   =>   (l@n: e) :: (l@(n+1): T)                  [6.5]
```

## 7. Universes

An atom is **on level n** when every name in it, at any depth, has level `n`. `Univ n` is the set of all tuples whose atoms are all on level `n+1`.

```
e :: Univ n   iff   every atom of every tuple of e
                    is on level n                       [7.1]
x@n :: Univ n                                           [7.2]
P@n within Univ n          P@n :: Univ (n+1)            [7.3]
Univ n :: Univ (n+1)                                    [7.4]
Univ n :: Univ n           does not hold, provided
                           at least one name exists     [7.5]
() :: Univ n               for every n                  [7.6]
a :: Univ n, b :: Univ n   =>   a, b :: Univ n          [7.7]
e :: Univ n   =>   {e} :: Univ n                        [7.8]
e :: Univ n   =>   (l@n: e) :: Univ n                   [7.9]
```

## 8. Projection

`t.i` (position, counted from 0): for each tuple of `t` that has an atom at position `i`, the one-atom tuple made of that atom.

`t.l` (label): for each tuple `u` of `t` and each atom of `u` of the form `{l@n, w}`, at any level `n`, the tuple `w`.

```
(a | b).i = a.i | b.i       !.i = !      ().i = !       [8.1]
(x@n, b).0 = x@n            when b has a tuple          [8.2]
(x@n, b).(i+1) = b.i                                    [8.3]
lift (t.i) = (lift t).i                                 [8.4]
a within b   =>   a.i within b.i                        [8.5]
t :: T       =>   t.i :: T.i                            [8.6]
(a | b).l = a.l | b.l                                   [8.7]
(l@n: e).l = e                                          [8.8]
(l@n: a, l@m: b).l = a | b     when a and b each
                               have a tuple             [8.9]
t.l = !      when no tuple of t has an atom {l@n, w}    [8.10]
lift (t.l) = (lift t).l                                 [8.11]
a within b   =>   a.l within b.l                        [8.12]
t :: T       =>   t.l :: T.l                            [8.13]
```

## 9. Functions

A function is a value: a set of steps.

### 9.1 Lambda and application

`(x :: D) => e` is the set of one-atom tuples `[u1 .. uk] => b` such that `k >= 1`, the lift of every `ui` is in `D`, and `b` is a tuple of `e` with `x` standing for the set `{u1, .., uk}` [9.1].

`F X` has two readings. They agree whenever every tuple of `F` is a single step [9.4]. Programs (section 13) use the general one.

- Single-step: all `b` such that `F` has a step `[u1 .. uk] => b` with every `ui` in `X` [9.2].
- General: take a tuple of `F` that consists only of steps `B1 => b1, .., Bm => bm`. If every concatenation `u1 .. um` with `ui` from `Bi` is in `X`, the result has the tuple `b1 .. bm`. Tuples of `F` containing a name or a box contribute nothing [9.3].

A body `f` (a map from terms to terms) is **continuous** when a tuple is in `f X` exactly when it is in `f B` for some finite list `B` of tuples of `X`. Continuous bodies are monotone [9.5]. Write `X/D` for the tuples `u` of `X` whose lift is in `D`.

```
(F | G) X = F X | G X          ! X = !                  [9.6]
x@n X = !                      (single-step reading)    [9.7]
F within F', X within X'   =>   F X within F' X'        [9.8]
((x :: D) => f x) X = f (X/D)  if X/D has a tuple,
                    = !        otherwise
                               (f continuous)           [9.9]
((x :: D) => f x) ! = !                                 [9.10]
f X within g X for all X   =>
    (x :: D) => f x  within  (x :: D) => g x            [9.11]
(l@n: F).l X = F X                                      [9.12]
() () = ()                                              [9.13]
lift (F X) = (lift F) (lift X)                          [9.14]
```

[9.14] holds in the general reading without condition, and in the single-step reading when every tuple of `F` is a single step.

Application filters the argument by the domain: alternatives outside `D` are dropped, and if none remain the result is `!`.

### 9.2 Lifting a lambda

`D` is **liftable** when every tuple of `D` is the lift of some tuple.

```
lift ((x :: D) => f x)  within  (x :: lift D) => g x
    when lift (f X) within g (lift X) for all X                 [9.15]
lift ((x :: D) => f x)  =  (x :: lift D) => g x
    when D is liftable and g (lift X) = lift (f X) for all X    [9.16]
```

### 9.3 Tuples of functions

Let every tuple of `F` and of `G` be a single step.

```
r in (F, G) X   iff   F has a step B => b, G has a step C => c,
                      r = b c, and u v is in X
                      for all u in B, v in C                    [9.17]
```

```
((x :: D) => f x, (y :: E) => g y) (a, b) = f a, g b            [9.18]
    when f, g are continuous,
         all tuples u with lift u in D have one common length,
         lift u in D for every tuple u of a,
         lift v in E for every tuple v of b,
         a and b each have a tuple
```

If in addition every step of `F` and `G` has at least one input, then for a single tuple `w`: `r` is in `(F, G) w` iff `w = u v`, `r = b c`, `b` in `F u`, `c` in `G v` for some split [9.19].

`((x :: D) => x, (y :: E) => y) X` is the set of tuples `u v` of `X` with lift `u` in `D` and lift `v` in `E` [9.20].

### 9.4 Domain and codomain

Take every tuple of `F` that consists only of steps `B1 => b1, .., Bm => bm`. `dom F` is the set of lifts of all concatenations `u1 .. um` with `ui` from `Bi`. `cod F` is the set of lifts of all `b1 .. bm` [9.21].

```
dom (F | G) = dom F | dom G      cod (F | G) = cod F | cod G    [9.22]
dom (F, G) = dom F, dom G        cod (F, G) = cod F, cod G
    when every tuple of F and of G is a single step             [9.23]
dom ((x :: D) => f x)  within  D                                [9.24]
F X :: cod F                     for every F and X              [9.25]
X :: T   =>   F X :: (lift F) T                                 [9.26]
```

[9.25] and [9.26] are in the general reading.

## 10. Fit

Fit is stated at the call `((x :: D) => e) a`, against the written domain `D`. An alternative `u` of `a` **fits** when `lift u` is in `D`.

```
a :: T, T within D   =>   every alternative of a fits            [10.1]

every alternative of a fits:
    ((x :: D) => e) a  =  e with x standing for all of a,
                          when a has an alternative; else !      [10.2]

no alternative of a fits:
    ((x :: D) => e) a  =  !                                      [10.3]
```

Between the two, the alternatives that do not fit are dropped [13.3].

## 11. Function types

```
(x :: A) -> B x    is    (x :: lift A) => B x                   [11.1]
A -> B             is    (x :: A) -> B     with B constant      [11.2]
```

```
F :: (x :: A) -> B x   iff   every tuple of F is a single step
    [u1 .. uk] => b with k >= 1, every lift ui in A,
    and lift b in B (lift {u1, .., uk})                         [11.3]
F :: A -> B   iff   the same with  lift b in B                  [11.4]
F :: A -> B   iff   dom F within A and cod F within B,
    when every tuple of F is a single step
    with at least one input                                     [11.5]
```

```
F :: (x :: A) -> B x   =>   F X :: B (lift X)   for every X,
    when B is monotone                                          [11.6]
F :: A -> B   =>   F X :: B                     for every X     [11.7]
D within A, and f B0 :: B (lift B0) for every nonempty finite
    B0 whose tuples have their lifts in D
    =>   (x :: D) => f x  ::  (x :: A) -> B x                   [11.8]
A within A', B within B'   =>   A -> B within A' -> B'          [11.9]
F | G :: A -> B   iff   F :: A -> B and G :: A -> B             [11.10]
```

`F X` in [11.6] and [11.7] is the single-step reading. The arrow is covariant in both positions: `A` bounds the inputs of `F` from above.

## 12. Functions generic over levels

`F` is **level-generic** when `lift F within F`.

```
F level-generic, X :: T   =>   F X :: F T                       [12.1]
```

A program (section 13) is **generic** when every constant `c` in it has `lift c within c` and every lambda domain `D` in it has `lift D within D`.

```
e generic, lift env(v) within env'(v) for every variable v
    =>   lift (e[env]) within e[env']                           [12.2]
e generic   =>   e with every free variable set to !
                 is level-generic                               [12.3]
```

The identity on the set of all tuples, `(x :: all) => x`, is level-generic [12.4].

## 13. Whole programs

A program is built from variables, constant terms, `,`, `|`, `{}`, `.i`, `.l`, `lift`, application (general reading) and `(x :: D) => e` with `D` a constant term. An environment gives a term to every free variable.

`up e` is `e` with every constant `c` replaced by `lift c` and every lambda domain `D` replaced by `lift D`. Nothing else changes.

```
env within env' at every variable   =>   e[env] within e[env']          [13.1]
e is continuous in each free variable                                   [13.2]
((x :: D) => e) a  =  e[x := a/D]   if a/D has a tuple,  else  !        [13.3]
((x :: D) => x, x) a  =  a/D, a/D                                       [13.4]
((x :: D) => (y :: E) => x, y) a b  =  a/D, b/E                         [13.5]
lift (e[env])  within  (up e)[lift env]                                 [13.6]
all lambda domains in e liftable   =>
    (up e)[lift env] = lift (e[env])                                    [13.7]
v :: G(v) for every variable v with value v and type G(v)
    =>   e[env] :: (up e)[G]                                            [13.8]
```

Checking a program is running its `up` on the types of its free variables: the result is a type of the program's value. [13.8] holds for every program.

By [13.4] a function sees its whole argument: `((x :: D) => x, x) (a | b)` contains the cross term `a/D, b/D`.

## Not specified

- Concrete syntax beyond the notation used here: precedence, how levels of names and labels are written or inferred.
- Any evaluation procedure. Terms have meanings as sets; nothing is said about computing or deciding `within` or `::`.
- A notion of rejected program, and which results are reported. An application where nothing fits yields `!`, and `! :: T` for every `T` [10.3, 13.8].
- Fit for a function that is not written as a lambda at the call, such as a variable, a sum of functions or a tuple of functions.
- Totality. `F :: A -> B` bounds `dom F` by `A`; it does not state `A within dom F`.
- Equality of `dom ((x :: D) => e)` with `D`.
- A characterisation of `(x :: A) -> B x` through `dom` and `cod`.
- Projection past a box or a step: [8.2] and [8.3] cover a leading name only.
- A rule for `F (a | b)` in terms of `F a` and `F b`, other than monotonicity and [13.4].
- Which universe, if any, contains function values and function types.
- A relation between `Univ n` and `lift`, and between `Univ n` and `Univ (n+1)` under `within`.
- Converses of [5.2], [7.7], [7.8].
- Recursion, an eta rule, substitution, equality of names.

## Appendix: rule to Lean name

| rule | Lean |
|---|---|
| 1.1 | `Letter`, `Word`, `Lang`, `Lang.ext`, `zero`, `one`, `sum`, `tup`, `atom`, `single`, `box`, `field` |
| 2.1 | `tup_assoc` |
| 2.2 | `tup_one`, `one_tup` |
| 2.3 | `tup_zero`, `zero_tup` |
| 2.4, 2.5 | `sum_assoc`, `sum_comm` |
| 2.6 | `sum_zero`, `sum_idem` |
| 2.7, 2.8 | `tup_sum`, `sum_tup` |
| 3.1 | `within`, `within_iff_sum` |
| 3.2, 3.3, 3.4 | `within_refl`, `within_trans`, `within_antisymm` |
| 3.5 | `zero_within` |
| 3.6 | `within_sum_left`, `within_sum_right` |
| 3.7 | `sum_within` |
| 3.8, 3.9 | `tup_within`, `sum_mono` |
| 4.1 | `Letter.lift`, `liftW`, `Lift`, `Letter.lower_lift`, `liftW_inj`, `Lift_liftW` |
| 4.2, 4.3 | `Lift_sum`, `Lift_tup` |
| 4.4 | `Lift_one`, `Lift_zero` |
| 4.5, 4.6 | `Lift_atom`, `Lift_box` |
| 4.7 | `Lift_within`, `Lift_mono` |
| 5.1 | `ofType` |
| 5.2, 5.3 | `ofType_tup`, `ofType_sum` |
| 5.4, 5.5 | `ofType_one`, `ofType_zero` |
| 5.6 | `ofType_Lift` |
| 5.7, 5.8 | `ofType_mono`, `ofType_anti` |
| 5.9, 5.10 | `atom_ofType`, `atom_not_ofType_self` |
| 5.11 | `big`, `atom_ofType_big` |
| 5.12 | `Bool_is_lift`, `values_ne_type` |
| 6.1 | `box_sum`, `box_zero` |
| 6.2 | `box_within`, `box_mono` |
| 6.3 | `ofType_box` |
| 6.4, 6.5 | `field_sum`, `field_ofType` |
| 7.1 | `Letter.isLevel`, `Letter.isLevel_lift`, `allLevel`, `allLevel_liftW`, `Univ`, `ofType_Univ` |
| 7.2 | `atom_ofType_Univ` |
| 7.3 | `big_within_Univ`, `big_ofType_Univ` |
| 7.4, 7.5 | `Univ_ofType_Univ`, `Univ_not_ofType_self` |
| 7.6, 7.7 | `one_ofType_Univ`, `tup_ofType_Univ` |
| 7.8, 7.9 | `box_ofType_Univ`, `field_ofType_Univ` |
| 8.1 | `proj`, `proj_sum`, `proj_zero`, `proj_one` |
| 8.2, 8.3 | `proj_head`, `proj_tail` |
| 8.4, 8.5, 8.6 | `Lift_proj`, `proj_mono`, `ofType_proj` |
| 8.7 | `get`, `get_sum` |
| 8.8, 8.9, 8.10 | `get_field`, `get_twice`, `get_missing` |
| 8.11, 8.12, 8.13 | `Lift_get`, `get_mono`, `ofType_get` |
| 9.1 | `graph`, `graph_step`, `graph_single`, `graph_strict`, `Term.eval` (case `lam`) |
| 9.2 | `App` |
| 9.3 | `Apply`, `steps`, `prodList` |
| 9.4 | `Apply_one` |
| 9.5 | `Cont`, `Cont.mono` |
| 9.6 | `App_sum`, `App_zero`, `Apply_sum`, `Apply_zero` |
| 9.7 | `App_atom` |
| 9.8 | `App_mono`, `Apply_mono` |
| 9.9 | `App_graph` |
| 9.10 | `App_graph_zero` |
| 9.11 | `graph_mono` |
| 9.12 | `fn_in_record` |
| 9.13 | `Apply_unit` |
| 9.14 | `Lift_Apply`, `Lift_App` |
| 9.15 | `Lift_graph_within` |
| 9.16 | `Liftable`, `Lift_graph` |
| 9.17 | `Apply_tup` |
| 9.18 | `zip_pair`, `unlift` |
| 9.19 | `StrictF`, `zip_single` |
| 9.20 | `zip_id` |
| 9.21 | `dom`, `cod` |
| 9.22 | `dom_sum`, `cod_sum` |
| 9.23 | `dom_tup`, `cod_tup` |
| 9.24 | `dom_graph_within` |
| 9.25, 9.26 | `Apply_ofType_cod`, `Apply_check` |
| 10.1 | `fits_of_type` |
| 10.2, 10.3 | `Term.beta_fits`, `Term.beta_none` |
| 11.1, 11.2 | `piV`, `arrowV` |
| 11.3, 11.4 | `ofType_piV`, `ofType_arrowV` |
| 11.5 | `arrow_iff_dom_cod` |
| 11.6, 11.7 | `pi_sound`, `arrowV_sound` |
| 11.8 | `graph_ofType_piV` |
| 11.9, 11.10 | `arrowV_mono`, `sum_ofType_arrowV` |
| 12.1 | `LevelGeneric`, `generic_check` |
| 12.2 | `Term.Generic`, `Term.generic_within` |
| 12.3 | `Term.levelGeneric` |
| 12.4 | `everything`, `id_generic` |
| 13.1 | `Term`, `Env`, `Env.cons`, `Term.eval`, `Term.mono` |
| 13.2 | `Term.cont`, `Term.cont_body`, `Cont_id`, `Cont_const`, `Cont_tup`, `Cont_sum`, `Cont_lin`, `Lin`, `Cont_apply`, `Cont_graph` |
| 13.3 | `Term.beta` |
| 13.4, 13.5 | `dup_eval`, `curry_example` |
| 13.6 | `Term.up`, `Env.up`, `Term.up_within` |
| 13.7 | `Term.Typed`, `Term.eval_up` |
| 13.8 | `Term.check` |
