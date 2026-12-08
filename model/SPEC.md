# nagelfluh: the core

A term of nagelfluh means a set of flat tuples of atoms. Part I says what each former means and
which laws hold. Part II says how a term is run, what a type error is, and why a check tells the
truth about every run, and about whether its result exists.

Every rule is a definition or a theorem of the Lean core in `model/Core`. A rule ends with the
Lean names it is taken from, after a `·`; the Lean doc comment of each carries the rule's
number. Each section names its files. Where this text and the Lean differ, the Lean is right.
Build it with `lake build` in `model/`.

In the laws, `x@n` is the name `x` on level `n`, `a b c` are values, `S T A B D` are values
used as types, `F G` are functions, `l` is a label and `i` a position.

## How a term is written

This section is not from Lean. It fixes the spelling of the formers, what a name means, and what
a file is.

| written | former |
|---|---|
| `!`   `()` | nothing; the empty tuple |
| `#x`   `#x@n` | a name on level 0, or on level `n`; `n` may be negative |
| `a \| b`   `a & b`   `a, b` | sum, meet, tuple |
| `{a}`   `l: a` | a box; a box labelled `l` |
| `unbox a`   `a.l`   `a.i` | what an unlabelled box holds; what the boxes labelled `l` hold; the atom at position `i` |
| `lift a`   `lower a` | `a` one level up; one level down |
| `T*` | every run of atoms of `T` |
| `Atom`   `Atom@n` | any atom of data; any on level `n` |
| `Univ@n` | the type of the values on level `n`, `Atom@(n+1)*` |
| `e :: T` | the part of `e` that has the type `T` |
| `let x = v; e`   `let x :: T = v; e` | `e` with `v`, of the type `T`, for `x` |
| `(x :: D) => e`   `x => e` | a function; without a type its domain is `Any` |
| `A -> B`   `(x :: A) -> B` | a function type |
| `f a` | application |
| `fold f a` | fold |
| `μ T. d`   `mu T. d` | a recursive type |
| `key` | the key of the scope it is written in |

From loosest to tightest: `::`, `|`, `&`, `,`, `l:`, `->`, application, and `.l`, `.i` and
`T*`. So `a, b & c, d | e` is `((a, b) & (c, d)) | e`, and `f T*` is `f (T*)`. `lift`,
`lower` and `unbox` take one operand and `fold` two, as a function applied does: `lift f a` is
`(lift f) a`. A lambda and the codomain of `->` reach over `l:` and `->`, not over `,`, `&`,
`|` or `::`: `x => a, b` is `(x => a), b`, so `(x :: A) => b | (y :: C) => d` is a sum of two
functions as `A -> B | C -> D` is one of two function types, and `x => l: x` gives a record. A
`μ` reaches as far as it can. After `#`, before `:` and after `.` any word may be written, a
keyword too: atoms and labels are data. After `#` a number is a name too, `#42`, `#-3`, `#1.5`. A tuple and a box may end with `,`. A keyword is never
a name: `def let given mod use native
private lift lower μ mu unbox fold key Univ Atom`. A leaf is a name: the kernel has no
numbers and no texts, and no base type but the names on a level; a base type `P@n` of the Lean
core is one the kernel does not make.

### Scope

A binder puts a name in scope over what follows it: `let x = v; e` and `def x` over what follows
them, a parameter over its body, `μ T. d` over `d`, `mod m` and `use a.b` over what follows them,
and the environment over everything. At each place, a name means the set of all its definitions
in scope: nothing hides another, a parameter included. As data, the scope at a place is one
labelled box per binder, `(x: a) | (x: b) | (y: c)`, and the name `x` is its `.x`, `a | b`
[9.2] [9.3]: the order and the nesting of the binders do not matter, and a definition written
twice changes nothing [2.4] [2.5] [2.6].

`use a.b` binds `b` to `a.b`. `use e.*` binds every label every value of `e` has to what `e`
holds under it; those labels must be known where it is written.

### Files

```text
file            := inner_attribute* (attribute* item ";")*
inner_attribute := "#" "!" "[" name "]"
attribute       := "#" "[" name "]"
item            := def | given | module | use
def             := "private"? "def" name "::" type "=" term
                 | "private"? "native" "def" name "::" type
given           := "given" name "::" type
module          := "private"? "native"? "mod" name
use             := "use" path | "use" e "." "*"
```

A file is the record of its declarations in order, each `def` and each `mod` that is not
`private`, each entry its name. A `given x :: T` makes the rest of the file a function of `x`,
`(x :: T) => ‹the record of the rest›`, an element of the record with no label. The type of a
`def` is required: its value is tested against it, `e :: T`, and then met with it, `e & T`, so
that a function is the function on the domain its type gives [14.12]. A `let` with a type is
the same. A `native def x :: T` has its value from the host: the member `x` of the native module
of the file's name. A value is as given; a function is the lambdas over the domains of `T`, in
order, around an operation of the host [21.2] given the result type of `T` first, as the bound
of what it gives, and then each argument. A parameter named in `T` is its argument lifted in
the types after it, as in any function type [14.1]. The check goes by `T`. `mod m` binds `m` to the file `m`; files
form a DAG. The entry `main` holds a file's result by convention. Unless a file says
`#![no_std]`, it starts with `private mod std; use std.prelude.*;`. The prelude defines
`Any`, any data, as `Atom*` [10.8], and `Type` as `Univ@1`; the rules below write `Any` for
that data.

### Ahead of the Lean core

The kernel holds these where the Lean core does not yet; the rules below will follow:

- A tuple applied to an argument gives each part the whole argument, `(f, g) z = (f z, g z)`;
  the argument is not cut. Data and a box, labelled or not, are constants: applied, each gives
  itself, and nothing when the argument is nothing. Applying what holds no function is a
  warning, not a type error. This replaces [12.7], [12.8], [24.16] and [25.6] for data, pairs
  and boxes.
- `a | a` is `a` for values that are not data too [2.6].

# Part I: what a term means

## 1. Values

Lean: `Value.lean`

- **[1.1]** An atom is a leaf `x@n`, a name on an integer level; or a box `{w}` or `l: w`, a
  tuple with an optional label, where the label belongs to the box and has no level; or a step
  `[u₁ .. uₖ] => b`, which says: given all the tuples `u₁ .. uₖ`, the tuple `b` is an answer.
  · `Atom`
- **[1.2]** A tuple is a flat sequence of atoms. · `Tuple`
- **[1.3]** A value is a set of tuples. A term means a value. · `Value`
- **[1.4]** Two values with the same tuples are equal. · `Value.ext`
- **[1.5]** `!` has no tuple. · `nothing`
- **[1.6]** `()` has the empty tuple only. · `unit`
- **[1.7]** `a | b` has the tuples of `a` and those of `b`. · `sum`
- **[1.8]** `a & b` has the tuples in both. · `meet`
- **[1.9]** `a, b` has every `u ++ v` with `u` from `a` and `v` from `b`. · `tuple`
- **[1.10]** `a within b` holds when every tuple of `a` is one of `b`. It is a judgment, not a
  value. · `within`
- **[1.11]** A finite value is the set of the tuples of a list; `a` is something when it has a
  tuple. · `ofList`, `single`, `Inhabited`

## 2. Tuples and sums

Lean: `Value.lean`

- **[2.1]** `(a, b), c = a, (b, c)` · `tuple_assoc`
- **[2.2]** `a, () = a` and `(), a = a` · `tuple_unit`, `unit_tuple`
- **[2.3]** `a, ! = !` and `!, a = !` · `tuple_nothing`, `nothing_tuple`
- **[2.4]** `(a | b) | c = a | (b | c)` · `sum_assoc`
- **[2.5]** `a | b = b | a` · `sum_comm`
- **[2.6]** `a | ! = a` and `a | a = a` · `sum_nothing`, `sum_idem`
- **[2.7]** `a, (b | c) = (a, b) | (a, c)` · `tuple_sum`
- **[2.8]** `(a | b), c = (a, c) | (b, c)` · `sum_tuple`

## 3. Within

Lean: `Value.lean`

- **[3.1]** `a within b` exactly when `a | b = b`. · `within_iff_sum`
- **[3.2]** `a within a` · `within_refl`
- **[3.3]** `a within b` and `b within c` give `a within c`. · `within_trans`
- **[3.4]** `a within b` and `b within a` give `a = b`. · `within_antisymm`
- **[3.5]** `! within a` · `nothing_within`
- **[3.6]** `a within a | b` and `b within a | b` · `within_sum_left`, `within_sum_right`
- **[3.7]** `a | b within c` exactly when `a within c` and `b within c`. · `sum_within`
- **[3.8]** `a within A` and `b within B` give `a, b within A, B`. · `tuple_mono`
- **[3.9]** `a within A` and `b within B` give `a | b within A | B`. · `sum_mono`

## 4. Meet

Lean: `Value.lean`

- **[4.1]** `a & b = b & a` · `meet_comm`
- **[4.2]** `(a & b) & c = a & (b & c)` · `meet_assoc`
- **[4.3]** `a & a = a` · `meet_idem`
- **[4.4]** `a & ! = !` · `meet_nothing`
- **[4.5]** `a & (b | c) = (a & b) | (a & c)` · `meet_sum`
- **[4.6]** `a & b within a` and `a & b within b` · `meet_within_left`, `meet_within_right`
- **[4.7]** `c within a & b` exactly when `c within a` and `c within b`: the meet is the largest
  value within both. · `within_meet`
- **[4.8]** `a within b` exactly when `a & b = a`. · `within_iff_meet`
- **[4.9]** `a within A` and `b within B` give `a & b within A & B`. · `meet_mono`

## 5. Levels

Lean: `Level.lean`

Every name is on a level, an integer. Moving the levels is a symmetry of everything: no value
is special for being on level 0.

- **[5.1]** `x@n` is the value with the one tuple of the one leaf `x@n`. · `leaf`
- **[5.2]** An atom moved by `k` levels has every name in it `k` levels higher, at any depth:
  in boxes, in the inputs and the outputs of steps. A label does not move. · `Atom.shift`,
  `shiftT`
- **[5.3]** Moving by `j` and then by `k` is moving by `j + k`; moving by 0 changes nothing.
  · `Atom.shift_shift`, `Atom.shift_zero`
- **[5.4]** `lift a` has every tuple of `a`, one level up. · `lift`
- **[5.5]** `lower a` has every tuple of `a`, one level down. · `lower`
- **[5.6]** `lower (lift a) = a` and `lift (lower a) = a`: every value is the lift of a value.
  · `lower_lift`, `lift_lower`
- **[5.7]** Lifting a tuple loses nothing: two tuples with the same lift are equal.
  · `liftT_inj`
- **[5.8]** `lift a within b` exactly when `a within lower b`. · `lift_within_iff`
- **[5.9]** `lift a within lift b` exactly when `a within b`. · `lift_within`
- **[5.10]** `lift (a | b) = lift a | lift b` · `lift_sum`
- **[5.11]** `lift (a & b) = lift a & lift b` · `lift_meet`
- **[5.12]** `lift (a, b) = lift a, lift b` · `lift_tuple`
- **[5.13]** `lift ! = !` and `lift () = ()` · `lift_nothing`, `lift_unit`
- **[5.14]** `lift x@n = x@(n+1)` · `lift_leaf`
- **[5.15]** `lower` goes through `|`, `&` and `,` as `lift` does. · `lower_sum`, `lower_meet`,
  `lower_tuple`

## 6. Types

Lean: `Level.lean`

A type is a value one level up.

- **[6.1]** `e :: T` holds when `lift e within T`. · `ofType`
- **[6.2]** `e :: T` exactly when `e within lower T`: the values of type `T` are `lower T`.
  · `ofType_iff_within_lower`
- **[6.3]** `e :: T` exactly when `e & lower T = e`: all of `e` fits. · `ofType_iff_fits`
- **[6.4]** `a :: A` and `b :: B` give `a, b :: A, B`. · `ofType_tuple`
- **[6.5]** `a | b :: T` exactly when `a :: T` and `b :: T`. · `ofType_sum`
- **[6.6]** `() :: ()` · `ofType_unit`
- **[6.7]** `! :: T` for every `T`. · `ofType_nothing`
- **[6.8]** `x :: lift A` exactly when `x within A`. · `ofType_lift`
- **[6.9]** A type may grow: `e :: T` and `T within T'` give `e :: T'`. · `ofType_mono`
- **[6.10]** A value may shrink: `e :: T` and `e' within e` give `e' :: T`. · `ofType_anti`
- **[6.11]** `x@n :: x@(n+1)` · `leaf_ofType`
- **[6.12]** `x@n :: x@n` does not hold. · `leaf_not_ofType_self`
- **[6.13]** A base type `P@n` has every name that passes `P`, on level `n + 1`. `Num` is one.
  · `baseType`
- **[6.14]** `x@n :: P@n` exactly when `x` passes `P`. · `leaf_ofType_baseType`
- **[6.15]** `lift (t@0 | f@0) = t@1 | f@1`, and the values `t@0 | f@0` are not their type.
  · `bool_is_lift`, `values_ne_type`

## 7. Formers that work tuple by tuple

Lean: `Linear.lean`

- **[7.1]** A former is linear when it is given by what it makes of one tuple, and makes the
  same one level up. On a value it is that, on each tuple, summed. · `Linear`, `Linear.run`
- **[7.2]** Bigger in, bigger out. · `Linear.run_mono`
- **[7.3]** Sums go through, and `!` gives `!`. · `Linear.run_sum`, `Linear.run_nothing`
- **[7.4]** `lift` goes through. · `Linear.lift_run`
- **[7.5]** Typing goes through: `t :: T` gives `L t :: L T`. · `Linear.ofType_run`
- **[7.6]** The linear formers are `{a}` and `l: a`, `unbox a`, `a.l`, `a.i`, `lift a` and
  `lower a`. · `Linear.boxing`, `Linear.unboxing`, `Linear.getting`, `Linear.projecting`,
  `Linear.lifting`, `Linear.lowering`

## 8. Boxes

Lean: `Linear.lean`

- **[8.1]** `{a}` has one box `{u}` for each tuple `u` of `a`; `l: a` one box labelled `l`.
  `l: a` is not a box around a name `l`. · `box`, `field`
- **[8.2]** `unbox a` has what each tuple of `a` that is one box with the label holds.
  · `unbox`
- **[8.3]** `{a | b} = {a} | {b}`, with or without a label. · `box_sum`
- **[8.4]** `{!} = !` · `box_nothing`
- **[8.5]** `{a} within {b}` exactly when `a within b`. · `box_within`, `box_mono`
- **[8.6]** `lift {a} = {lift a}` · `lift_box`
- **[8.7]** `{a} :: {A}` exactly when `a :: A`, with or without a label. · `ofType_box`
- **[8.8]** `{a} & {b} = {a & b}` under one label. · `box_meet_box`
- **[8.9]** Boxes with different labels share nothing. · `box_meet_box_ne`
- **[8.10]** `unbox {a} = a`; under another label it is `!`. · `unbox_box`, `unbox_box_ne`
- **[8.11]** `{unbox a} within a` · `box_unbox_within`
- **[8.12]** `unbox (a | b) = unbox a | unbox b`, and `a within b` gives
  `unbox a within unbox b`. · `unbox_sum`, `unbox_mono`
- **[8.13]** `lift (unbox a) = unbox (lift a)` · `lift_unbox`
- **[8.14]** `t :: T` gives `unbox t :: unbox T`. · `ofType_unbox`

## 9. Labels and positions

Lean: `Linear.lean`

- **[9.1]** `t.l` has what every box labelled `l` in a tuple of `t` holds. · `get`
- **[9.2]** `(a | b).l = a.l | b.l` · `get_sum`
- **[9.3]** `(l: e).l = e` · `get_field`
- **[9.4]** `(l: a, l: b).l = a | b`, when neither is `!`. · `get_twice`
- **[9.5]** A label that no tuple has gives `!`. · `get_missing`
- **[9.6]** `lift (t.l) = (lift t).l` · `lift_get`
- **[9.7]** `a within b` gives `a.l within b.l`. · `get_mono`
- **[9.8]** `t :: T` gives `t.l :: T.l`. · `ofType_get`
- **[9.9]** Looking up a label is opening the boxes among the atoms. · `get_eq_unbox_atoms`,
  `atoms`
- **[9.10]** `t.i` has the atom at position `i`, counted from 0, of each tuple of `t` that has
  one. · `proj`
- **[9.11]** `(a | b).i = a.i | b.i` · `proj_sum`
- **[9.12]** `!.i = !` and `().i = !`: past the end there is nothing. · `proj_nothing`,
  `proj_unit`
- **[9.13]** `(x@n, b).0 = x@n`, unless `b` is `!`. · `proj_head`
- **[9.14]** `(x@n, b).(i+1) = b.i` · `proj_tail`
- **[9.15]** `lift (t.i) = (lift t).i` · `lift_proj`
- **[9.16]** `a within b` gives `a.i within b.i`. · `proj_mono`
- **[9.17]** `t :: T` gives `t.i :: T.i`. · `ofType_proj`

## 10. Universes and run types

Lean: `Universe.lean`

- **[10.1]** Data is what holds no function: a name, or a box of data. An atom is on level `n`
  when it is data and every name in it, at any depth, is on level `n`. A step is on no level.
  · `Atom.isData`, `isData`, `Atom.onLevel`, `onLevel`
- **[10.2]** `Atom` has every tuple of one atom of data. · `anyAtom`
- **[10.3]** `Atom@n` has every tuple of one atom on level `n`. · `atomOn`
- **[10.4]** `T*` has every tuple whose atoms are each in `T`. · `star`
- **[10.5]** `Any` has every tuple of data. · `anything`
- **[10.6]** `Univ n` has every tuple on level `n + 1`: it is the type of the values on level
  `n`. · `univ`
- **[10.7]** Every tuple, functions included, is the top of `within`. It is not a type the
  language can write. · `everything`, `within_everything`
- **[10.8]** `Any = Atom*` · `star_anyAtom`
- **[10.9]** `Univ n = Atom@(n+1)*` · `star_atomOn`
- **[10.10]** `Univ n within Any` · `univ_within_anything`
- **[10.11]** `S within T` gives `S* within T*`. · `star_mono`
- **[10.12]** `() within T*` · `unit_within_star`
- **[10.13]** `T*, T* = T*` · `star_tuple`
- **[10.14]** `lift Any = Any` and `lift Atom = Atom` · `lift_anything`, `lift_anyAtom`
- **[10.15]** `lift Atom@n = Atom@(n+1)` · `lift_atomOn`
- **[10.16]** `lift (T*) = (lift T)*` · `lift_star`
- **[10.17]** `lift (Univ n) = Univ (n+1)` · `lift_univ`
- **[10.18]** `unbox Any = Any` and `unbox Atom = Any` · `unbox_anything`, `unbox_anyAtom`
- **[10.19]** `unbox Atom@(n+1) = Univ n` and `unbox (Univ n) = Univ n` · `unbox_atomOn`,
  `unbox_univ`
- **[10.20]** `unbox (T*) = unbox T` · `unbox_star`
- **[10.21]** `e :: Univ n` exactly when every tuple of `e` is on level `n`. · `ofType_univ`
- **[10.22]** `x@n :: Univ n` · `leaf_ofType_univ`
- **[10.23]** `P@n within Univ n` and `P@n :: Univ (n+1)` · `baseType_within_univ`,
  `baseType_ofType_univ`
- **[10.24]** `Univ n :: Univ (n+1)` · `univ_ofType_univ`
- **[10.25]** `Univ n :: Univ n` does not hold, as soon as there is one name.
  · `univ_not_ofType_self`
- **[10.26]** `() :: Univ n` for every `n`. · `unit_ofType_univ`
- **[10.27]** `a :: Univ n` and `b :: Univ n` give `a, b :: Univ n`. · `tuple_ofType_univ`
- **[10.28]** `e :: Univ n` gives `{e} :: Univ n`, with or without a label. · `box_ofType_univ`

## 11. Continuity

Lean: `Continuous.lean`

- **[11.1]** A former `f` is continuous when a tuple is in `f X` exactly when it is in `f B`
  for some finite part `B` of `X`. · `Cont`
- **[11.2]** A continuous former is monotone: bigger in, bigger out. · `Cont.mono`
- **[11.3]** The identity, a constant, `|`, `&`, `,`, a linear former after a continuous one,
  and a former continuous in each of two arguments are continuous. · `Cont_id`, `Cont_const`,
  `Cont_sum`, `Cont_meet`, `Cont_tuple`, `Linear.cont`, `Cont_comp`

## 12. Functions

Lean: `Function.lean`

A function is a value like any other: a set of steps.

- **[12.1]** The function with domain `A` and body `f` has every step that asks for something,
  all of it in `A`, and answers with a tuple of `f` of what it asked for. `(x :: D) => e` is
  this with `A = lower D`: the surface writes the domain one level up, as a type. · `lambda`
- **[12.2]** `F X` has the output of every step of `F` whose inputs are all in `X`. · `app`
- **[12.3]** A wider domain and a bigger body make a bigger function. · `lambda_mono`
- **[12.4]** The lift of a function is the function one level up: its domain lifted, its body
  lifted. · `lift_lambda`
- **[12.5]** Bigger function, bigger argument, bigger result. · `app_mono`
- **[12.6]** `(F | G) X = F X | G X` and `! X = !` · `app_sum`, `nothing_app`
- **[12.7]** A name, a box and `()` are not functions: applied, they give `!`. · `leaf_app`,
  `box_app`, `unit_app`
- **[12.8]** A tuple of two functions is not a function: it applies to nothing. · `tuple_app`
- **[12.9]** `lift (F X) = (lift F) (lift X)` · `lift_app`
- **[12.10]** Applying a function runs its body on the part of the argument in its domain, as
  one whole value; when nothing of the argument is in the domain the result is `!`.
  · `app_lambda`, `guarded`
- **[12.11]** The identity on `A` keeps the part of the argument in `A`. · `app_identity`
- **[12.12]** A function is strict when every step asks for something, and nothing but a
  function when it holds single steps only. A lambda is both. · `Strict`, `SingleSteps`,
  `lambda_strict`, `lambda_singleSteps`
- **[12.13]** A strict function given `!` gives `!`. · `app_nothing`, `app_lambda_nothing`
- **[12.14]** A function in a record comes out as it went in: `(l: F).l X = F X`.
  · `fn_in_record`
- **[12.15]** Two functions given the same argument are written with a lambda,
  `x => (F x, G x)`; the pair `(F, G)` is not a function. · `pairing`, `app_pairing`
- **[12.16]** A lambda and an application are continuous in what they depend on.
  · `Cont_lambda`, `Cont_app`

## 13. What a function takes and gives

Lean: `Arrow.lean`

- **[13.1]** `dom F` has every tuple that `F` asks for; `cod F` every tuple it can answer.
  Both are on the level of `F`. · `dom`, `cod`
- **[13.2]** `dom (F | G) = dom F | dom G`, and the same for `cod`. · `dom_sum`, `cod_sum`
- **[13.3]** A lambda asks only for what is in its domain. · `dom_lambda_within`
- **[13.4]** `F X within cod F` · `app_within_cod`
- **[13.5]** Checking a call is making it one level up: `X :: T` gives `F X :: (lift F) T`.
  · `app_check`
- **[13.6]** When the type of an argument is within a domain written as a type, all of the
  argument fits. · `fits_of_type`

## 14. Function types

Lean: `Arrow.lean`

A function type is a function: it takes any type within its domain and gives the type of the
result. It bounds from above: `F :: A -> B` says `F` asks only for values of type `A` and
answers only with values of type `B`, not that it answers all of `A`.

- **[14.1]** `(x :: A) -> B x` is the function with domain `A` and body `B` [12.1]. `A -> B`
  is the one whose body does not depend on the argument. · `arrow`
- **[14.2]** `F :: (x :: A) -> B x` exactly when every tuple of `F` is one step that asks for
  something, only for values of type `A`, and answers with a value of type `B` of what it
  asked. · `ofType_lambda`, `ofType_arrow`
- **[14.3]** A function of type `(x :: A) -> B x`, given `X`, answers with values of type
  `B (lift X)`. · `pi_sound`
- **[14.4]** A function of type `A -> B` answers with values of type `B`, whatever it is
  given. · `arrow_sound`
- **[14.5]** A lambda has a function type when its domain has the type's domain and its body,
  on every finite part of the domain, the type's result. · `lambda_ofType_lambda`
- **[14.6]** `A within A'` and `B within B'` give `A -> B within A' -> B'`. · `arrow_mono`
- **[14.7]** An arrow from `!` or to `!` holds no function. · `arrow_nothing_left`,
  `arrow_nothing_right`
- **[14.8]** `A -> B within A' -> B'` exactly when `A within A'` and `B within B'`, unless a
  side of the first is `!`. So `within` between function types looks at no function.
  · `arrow_within_arrow`
- **[14.9]** `lift (A -> B) = lift A -> lift B` · `lift_arrow`
- **[14.10]** `(A -> B) & (A' -> B') = (A & A') -> (B & B')` · `arrow_meet_arrow`
- **[14.11]** Two functions share a function: it takes what both take and gives what both
  give. · `lambda_meet_lambda`
- **[14.12]** A function met with an arrow is the function restricted: its domain narrowed to
  the arrow's left side, its results kept to the right side. · `lambda_meet_arrow`
- **[14.13]** A function shares nothing with `Any`. · `lambda_meet_anything`
- **[14.14]** A function given an argument that shares nothing with its domain gives `!`. So a
  function whose parameter is `Any` gets nothing from a function, and cannot be given to
  itself. · `app_lambda_disjoint`, `app_data_of_function`, `self_application`
- **[14.15]** `F | G :: A -> B` exactly when `F :: A -> B` and `G :: A -> B`.
  · `sum_ofType_arrow`
- **[14.16]** For a strict function of single steps, `F :: A -> B` exactly when `dom F :: A`
  and `cod F :: B`. · `arrow_iff_dom_cod`
- **[14.17]** Every such function has the type `lift (dom F) -> lift (cod F)`, and that type
  is within every other arrow type of it. · `ofType_least_arrow`, `least_arrow_within`

## 15. Fold

Lean: `Fold.lean`

- **[15.1]** `fold F a` rebuilds every tuple of `a` from the inside out. A name and a step stay
  as they are; a tuple is folded atom by atom; a box is folded inside and then given to `F`,
  label included: with `h = fold F`, `h {u} = F {h u}` and `h (l: u) = F (l: h u)`.
  · `fold`, `foldAtom`, `foldTuple`
- **[15.2]** `fold F ! = !` and `fold F () = ()` · `fold_nothing`, `fold_unit`
- **[15.3]** `fold F (a | b) = fold F a | fold F b` · `fold_sum`
- **[15.4]** `fold F (a, b) = fold F a, fold F b` · `fold_tuple`
- **[15.5]** `fold F x@n = x@n` · `fold_leaf`
- **[15.6]** A box around one tuple `w` folds to `F {fold F w}`. · `fold_box_single`
- **[15.7]** `fold F {a} within F {fold F a}`, with or without a label. · `fold_box_within`
- **[15.8]** Bigger function, bigger value, bigger fold. · `fold_mono`
- **[15.9]** `lift (fold F a) = fold (lift F) (lift a)` · `lift_fold`
- **[15.10]** Folding with the identity changes nothing; for data, the identity on `Any` does.
  · `fold_identity`, `fold_identity_data`
- **[15.11]** `T` is closed under `fold F` when it holds `()`, tuples of its tuples, and `F` of
  a box of its tuples. Folding anything lands in such a `T` that holds every name and step.
  · `FoldClosed`, `fold_within_closed`
- **[15.12]** `fold` is continuous in what it depends on. · `Cont_fold`
- **[15.13]** While `a` is folded, `F` is given pieces: each box of a tuple of `a`, its content
  folded. A fold of something is something, when `F` gives something for every piece it is
  given that is something. · `foldGiven`, `fold_inhabited`
- **[15.14]** Folding more with a bigger function gives it, for every piece, a piece that holds
  it. · `foldGiven_mono`

## 16. Recursive types

Lean: `Fold.lean`

- **[16.1]** `μX. B X` is the smallest `T` with `B T within T`. · `lfp`
- **[16.2]** Induction: `B T within T` gives `μX. B X within T`. · `lfp_induction`
- **[16.3]** For a monotone `B`, a recursive type is its own unfolding:
  `μX. B X = B (μX. B X)`. · `lfp_eq`, `lfp_unfold`, `lfp_fold`
- **[16.4]** The lift of a recursive type is the recursive type one level up. · `lift_lfp`
- **[16.5]** Folding a recursive type stays within `T` when folding one more layer does.
  · `fold_lfp_sound`

## 17. Hedge types

Lean: `Hedge.lean`

A hedge type is a value written with a closed list of formers: `!`, `()`, a name, a base type,
any name on a level, any name, a box of a type with one label or with any, `,`, `|`, `T*`,
`μ` with its variable only inside a box, and `A -> B`. Only the arrow holds functions. The
laws of sections 5 to 16 and of this one say what `lift`, `unbox`, `&`, `within` and `fold` do
to each former.

- **[17.1]** Any one name on level `n`; any one name. · `leafOn`, `anyLeaf`
- **[17.2]** A box with any label, or none, around a tuple of `T`. Every `{T}` and `l: T` is
  within it. · `anyBox`, `box_within_anyBox`, `anyBox_mono`
- **[17.3]** `Atom` is any name or any box of `Any`. · `anyAtom_eq`
- **[17.4]** `Atom@n = μA. (any name on n) | (any box of A*)` · `atomOn_eq_lfp`,
  `atomOn_unfold`, `atomLayer`
- **[17.5]** `T* = μX. () | T, X` for a type `T` of single atoms. Here `X` stands outside a
  box, so `T*` is a former of its own and `μ` goes through a box. · `star_eq_lfp`
- **[17.6]** `lift P@n = P@(n+1)`; any name on `n` lifts to any name on `n + 1`; any name to
  any name; any box of `T` to any box of `lift T`. · `lift_baseType`, `lift_leafOn`,
  `lift_anyLeaf`, `lift_anyBox`
- **[17.7]** Opening a box with any label gives its content. · `unbox_anyBox`
- **[17.8]** A name, a base type, a function and `()` are not boxes: opened, they give `!`.
  · `unbox_leaf`, `unbox_baseType`, `unbox_anyLeaf`, `unbox_lambda`, `unbox_unit`
- **[17.9]** `unbox (a, b) = (unbox a, b & ()) | (a & (), unbox b)` · `unbox_tuple`
- **[17.10]** Opening a recursive type is opening its unfolding. · `unbox_lfp`
- **[17.11]** `S* & T* = (S & T)*` · `star_meet_star`

## 18. Deciding `within`

Lean: `Machine.lean`, `Recognised.lean`

- **[18.1]** An alphabet sorts the names, the labels and the steps into finitely many kinds. A
  hedge machine has finitely many states, reads a tuple from its end to its start, and before
  a box has read what the box holds. A value is recognised when it is the tuples a machine
  accepts. · `Alphabet`, `Machine`, `Machine.value`, `Recognised`
- **[18.2]** `S & T`, `S | T` and what is not in `T` are recognised when `S` and `T` are.
  · `Recognised.meet`, `Recognised.sum`, `Recognised.compl`
- **[18.3]** Between recognised values, `within` and equality can be decided, and so can
  whether one is `!`. · `Machine.decideWithin`, `Machine.decideEq`,
  `Machine.decideInhabited`
- **[18.4]** Recognised are `!`, `()`, every tuple, one atom of given kinds, a box of given
  labels around a recognised type, `T*` and `S, T` of recognised types, and `Univ n` and `Any`
  over an alphabet that tells the levels and the steps apart.
  · `recognised_nothing`, `recognised_unit`, `recognised_everything`, `recognised_atomsOf`,
  `Recognised.boxesOf`, `Recognised.star`, `Recognised.tuple`, `recognised_deep`,
  `recognised_univ`, `recognised_anything`

## 19. Counting with fold

Lean: `Peano.lean`

- **[19.1]** The number `k` is `z: ()` under `k` boxes labelled `s`. `NatTree` is
  `μX. z: () | s: X`. A number is its own lift, so it has the type `NatTree`. · `numeral`,
  `NatTree`, `numeral_within_NatTree`, `numeral_ofType_NatTree`
- **[19.2]** The counting handler is `((_ :: z: ()) => Z) | ((x :: s: D) => F x.s)`, for two
  different labels `z` and `s`.
  · `counter`, `counter_zero`, `counter_succ`
- **[19.3]** Folding the number `k` with it applies a strict `F` to `Z`, `k` times, when the
  results stay in `D`. · `fold_numeral`, `iterate`, `iterate_within`
- **[19.4]** Folding all of `NatTree` with it stays within any `T` that holds `Z`, is closed
  under `F` and is within `D`. · `fold_NatTree_sound`
- **[19.5]** A loop checks when its start has the type and one step keeps the type: `Z :: T`
  and `(lift F) T within T` give `F^k Z :: T` for every `k`. · `iterate_check`, `lift_iterate`

## 20. Terms

Lean: `Term.lean`

- **[20.1]** A term is a variable, a constant value, `a, b`, `a | b`, `a & b`, a linear former
  of a term [7.6], `x = v; e`, a lambda with its domain on the level of the argument, `f a`,
  or `fold f a`. An environment gives a value to every free variable, and the value of a term
  is the meaning of its former on the values of its parts. · `Term`, `Env`, `Term.eval`
- **[20.2]** `e :: T` as a term is `e & lower T`; `(x :: D) => e` is the lambda with the
  domain `lower D`. · `Term.ascribe`, `Term.fn`, `Term.eval_ascribe`
- **[20.3]** Bigger environment, bigger value. · `Term.mono`
- **[20.4]** A term is continuous in each of its variables. · `Term.cont`
- **[20.5]** Beta: applying a lambda is running its body with the parameter standing for the
  part of the argument in the domain, as one whole value; `!` when no part is. · `Term.beta`
- **[20.6]** When all of the argument is in the domain, the body runs on all of it; when none
  is, the result is `!`. · `Term.beta_fits`, `Term.beta_none`
- **[20.7]** A definition is not an application: `x = !; ()` is `()`, where
  `((x :: D) => ()) !` is `!`. · `Term.define_not_strict`, `Term.app_lam_strict`
- **[20.8]** `up e` is `e` with every constant lifted. In the environment one level up it has
  the lifted value: an equality, for every term. · `Term.up`, `Term.eval_up`,
  `Term.up_within`
- **[20.9]** Checking a term is running it one level up on the types of its variables: the
  result is a type of its value. · `Term.check`
- **[20.10]** Checking at level `k`: run the term `k` levels up, each variable either `k`
  levels up, which keeps it known, or any larger value on that level, which forgets it. The
  result holds the value of the term `k` levels up. · `Term.check_level`, `Term.upN`, `liftN`,
  `Term.eval_upN`
- **[20.11]** A function is level-generic when it holds its own lift. It can be called with a
  type, and that checks the call: `X :: T` gives `F X :: F T`. · `LevelGeneric`,
  `generic_check`
- **[20.12]** A term whose constants each hold their own lift is generic: run on lifted
  variables it holds the lift of its value, and closed it is level-generic. The identity on
  `Any` is. · `Term.Generic`, `Term.generic_within`, `Term.levelGeneric`, `identity_generic`,
  `id_generic`
- **[20.13]** A function sees its whole argument: `((x :: D) => x, x) a` is `a/D, a/D`, cross
  terms included, where `a/D` is the part of `a` in the domain. · `Term.dup_eval`
- **[20.14]** A function of two arguments takes them one at a time:
  `((x :: D) => (y :: E) => x, y) a b` is `a/D, b/E`. · `Term.curry_example`

# Part II: how a term is run

Lean: `Evaluator.lean` for sections 21 to 24.

## 21. Data and operations

Lean: `Evaluator.lean`

- **[21.1]** The evaluator takes any data with an order (within), a least element (`!`), `&`,
  `|`, with `&` distributing over `|`, a way to move levels, least fixed points, and `fold` on
  data together with what a fold hands to its function, all of it and piece by piece; each
  grows with its arguments and commutes with moving levels. A fold of something is something,
  when its function gives something for every piece it is handed that is something
  [15.13], [15.14]. · `Data`
- **[21.2]** An operation on data is anything that grows with its two arguments. `,`, `&`,
  `|`, boxing and opening are operations. · `Op`
- **[21.3]** `μ x. o x y` is an operation: a recursive type is data, and is what its
  description gives for it. · `Op.mu`, `Op.mu_fix`
- **[21.4]** An operation moved `k` levels moves its arguments back, operates, and moves the
  result. · `Op.moved`
- **[21.5]** An operation is total when it gives something whenever it is given something.
  `,` and `|` are; `&` is not. · `Op.total`

## 22. Values

Lean: `Evaluator.lean`

- **[22.1]** A term of the evaluator is a variable, a constant, a pair and its two sides, a box
  and its opening, an operation on data, `a | b`, `e :: T` with `T` on the level of `e`,
  `x = v; e`, `(x :: T) => e` with `T` on the level of `x`, `A -> B`, `f a`, `fold f a`, or a
  term moved `k` levels. · `Term`
- **[22.2]** A value is data, marked known when it is exactly that data and otherwise
  something within it; a pair or a box that holds a function; alternatives `a | b`; a value
  "or nothing"; the value of a lambda, with its domain, body and environment; a function
  restricted to a type; a type `A -> B`; or some function of a type, of which nothing is known
  but the type. An environment is pairs nested to the right. · `Val`
- **[22.3]** Every value can be used as a type. A function is a function type: it takes what
  its domain takes, and the type of the result is what it gives. A restricted function takes
  what both the function and the type take: the domain of the type, its data narrowed to the
  data the function takes. · `Val.isFun`, `Val.dom`, `narrow`
- **[22.4]** A value is known when every part of it is known exactly. "Or nothing" never is.
  · `Val.known`
- **[22.5]** A value is absent when it is nothing, and present when it is certainly
  something. Data that is not known is something within its bound: it is present unless the
  bound is `!`. What may be nothing is written "or nothing". · `Val.absent`, `Val.present`,
  `Val.nothing`
- **[22.6]** The data in a value is all its alternatives that are data. It is known when each
  of them is, and certainly something when one of them is. · `Val.dpart`, `Val.dknown`,
  `Val.dsome`
- **[22.7]** `v` or nothing; of a value that is already "or nothing" it is the value. · `opt`
- **[22.8]** A side of a pair, the content of a box and a variable of an environment are read
  through alternatives and through "or nothing"; where the value has no such part they are
  nothing. · `Val.fst`, `Val.snd`, `Val.unbox`, `lookup`
- **[22.9]** An operation works on the data in its arguments. The result is known when both
  are. Else it is something within what the operation gives for the bounds, when the operation
  is total [21.5] and both arguments are certainly something; else that, or nothing.
  · `primV`
- **[22.10]** A term and a value moved `k` levels have every constant and every operation in
  them moved. · `Term.shift`, `shiftV`
- **[22.11]** A record is strict. The pair of two values is nothing when a side is nothing, as
  `a, ! = !` [2.3]; the pair when both sides are certainly something; else the pair, or
  nothing. The same for a box, as `{!} = !` [8.4]. · `mkPair`, `mkBox`

## 23. Fitting

Lean: `Evaluator.lean`

- **[23.1]** `fit t v` is the part of the value `v` that fits the type `t`. Data meets the
  data in `t`: known when both are; something, when all of it is within data that is known;
  else it may be nothing. A pair meets a pair type side by side, a box a box type, each
  strictly [22.11]: where a part does not fit, the record does not. A function `g` meets a
  function type `t` as `g` restricted to `t` [23.4]. Alternatives and "or nothing" are fitted
  part by part. Anything else gives nothing. · `fit`, `fitData`, `fitPair`, `fitBox`, `fitFn`
- **[23.2]** `t` misses `v` when some part of `v` is not taken by `t`: data not within the
  data in `t`, a pair no pair type in `t` takes, a box no box type takes, a function where `t`
  has no function type. · `miss`, `missPair`, `missBox`, `missFn`
- **[23.3]** Fitting `v` at `t` loses something when `t` misses `v`, or when `v` is something
  and `t` is not known exactly. A fit against a type that is only bounded proves nothing. A
  value that loses something does not fit. · `Lost`, `Unfit.lost`
- **[23.4]** A function restricted to a function type takes what both take [22.3], as a
  function met with an arrow has its domain narrowed [14.12]. Where they take nothing in
  common it is nothing, as an arrow from `!` holds no function [14.7]; where they certainly
  take something it is the restricted function; else that, or nothing. · `mkCast`
- **[23.5]** Something of a type, not known further: for data, something within it; for a
  function type, some function of that type; pairs, boxes and alternatives part by part.
  · `someOf`
- **[23.6]** The functions, the pairs and the boxes in a value are those among its
  alternatives; in a type, they are its function types, pair types and box types.
  · `Val.fns`, `Val.pairs`, `Val.boxes`
- **[23.7]** A value does not fit a type also when a pair in it fits no pair type of the type,
  a side not fitting; when a box fits no box type; or when its functions fit no function type
  of the type [23.8]. · `Unfit.pair`, `Unfit.box`, `Unfit.fn`, `UnfitPair`, `UnfitBox`
- **[23.8]** A function type is a contract, settled where a function is fitted. The functions
  in a value fit a function type when, restricted to it and given something it takes [23.5],
  they take all of it together, alternatives taking what any of them takes; they drop
  nothing; the type drops nothing as a function; and what each gives fits the type of the
  result [25.11]. An `Int` function is not a `Num -> Num`, and neither is a function on
  `Num` that gives a text. This asks more than [14.2], where a function has every arrow type
  that bounds it. · `UnfitFn`

## 24. The rules

Lean: `Evaluator.lean`

`e` in the environment `ρ` has a result:

- **[24.1]** A variable has what the environment holds for it. · `Eval.var`
- **[24.2]** A constant has itself, known. · `Eval.const`
- **[24.3]** A pair has the strict pair of the results; a box the strict box of the result
  [22.11]. · `Eval.pair`, `Eval.box`
- **[24.4]** A side of a pair and the opening of a box read the result [22.8]. · `Eval.fst`,
  `Eval.snd`, `Eval.unbox`
- **[24.5]** An operation works on the data in the results [22.9]. · `Eval.prim`
- **[24.6]** `a | b` has the alternatives of the results. · `Eval.sum`
- **[24.7]** `e :: T` has the result of `e` fitted at the result of `T`. · `Eval.ascribe`
- **[24.8]** `x = v; e` has the result of `e` with the result of `v` in front of the
  environment. · `Eval.define`
- **[24.9]** A lambda has its domain's result, its body and the environment. · `Eval.lam`
- **[24.10]** `A -> B` has the arrow of the results. · `Eval.arrow`
- **[24.11]** `f a` has what the result of `f` gives applied to the result of `a`.
  · `Eval.app`
- **[24.12]** `fold f a`: the function is asked about every piece of data, and about something
  within it, and the fold of the data in `a` is computed from the answers. It is known when
  `a` and every answer are. Else it is something, when `a` is and the function gives something
  for something within every piece it is handed that is something; else it may be nothing.
  · `Eval.fold`, `foldV`, `allKnown`, `foldSome`
- **[24.13]** A term moved `k` levels has its result moved `k` levels. · `Eval.moved`

`f` applied to `a`:

- **[24.14]** A function runs on the part of the argument that fits its domain. · `Apply.fn`
- **[24.15]** Alternatives are each applied; a function "or nothing" gives its result or
  nothing. · `Apply.alt`, `Apply.maybe`
- **[24.16]** Data, a pair and a box are not functions: applied, they give nothing.
  · `Apply.data`, `Apply.pair`, `Apply.box`

A function on a parameter that fits its domain:

- **[24.17]** Given nothing, a function gives nothing. · `Run.clo_none`, `Run.arrow_none`,
  `Run.some_none`
- **[24.18]** The value of a lambda runs its body with the parameter in front of its
  environment. · `Run.clo`
- **[24.19]** `A -> B` gives `B` whatever it is given. · `Run.arrow`
- **[24.20]** Given a parameter that may be nothing, the result may be nothing. The body of
  a lambda runs on the parameter as what it is when it is something: it runs only then.
  · `Run.clo_maybe`, `Run.arrow_maybe`
- **[24.21]** A restricted function is applied, its type is asked for the type of the result,
  and the result is fitted to that. · `Run.cast`
- **[24.22]** What is not a function gives nothing. · `Run.other`
- **[24.23]** A function type gives the type of the result for a parameter: `A -> B` gives
  `B`, also for a parameter that may be nothing; any other function gives what it gives.
  · `Res.arrow`, `Res.other`
- **[24.24]** Some function of a type, given something, gives something of the type its type
  gives for it, or nothing. · `Run.some`

## 25. A type error

Lean: `Evaluator.lean`

A type error is a drop: the run meets a value where it does not fit, and drops the part.

- **[25.1]** A part of a term that runs in the term's environment drops something.
  · `Drops.part`, `Term.parts`
- **[25.2]** A side is taken of something that is not a pair; something that is not a box is
  opened. · `Drops.fst`, `Drops.snd`, `Drops.unbox`, `Val.lostPair`, `Val.lostBox`
- **[25.3]** An operation on data is given something that is not data. · `Drops.prim_left`,
  `Drops.prim_right`, `Val.lostData`
- **[25.4]** In `e :: T` the value does not fit the type. · `Drops.ascribe`
- **[25.5]** The body of a definition drops something. · `Drops.define`
- **[25.6]** Something that is not a function is applied to something. · `Drops.app_fun`,
  `Val.lostFun`
- **[25.7]** The argument does not fit the domain. Alternatives of functions take what any of
  them takes. Applying nothing drops nothing, so a function that may be nothing is asked as
  the function it may be. · `Drops.app_arg`, `Val.sure`
- **[25.8]** Something is dropped while the function is applied. · `Drops.app_run`,
  `DropsApply.fn`, `DropsApply.alt_left`, `DropsApply.alt_right`, `DropsApply.maybe`
- **[25.9]** The body of a function drops something on a parameter that is not nothing.
  · `DropsRun.clo`
- **[25.10]** A restricted function does not take all that its type lets through; or the
  function, or its type as a function, drops something. · `DropsRun.cast_arg`,
  `DropsRun.cast_fun`, `DropsRun.cast_type`, `DropsRun.some_type`
- **[25.11]** The result of a restricted function does not fit the type of the result. This
  is settled where the function is fitted when the type of the result is known there, and at
  the call when it depends on the argument. · `DropsRun.cast_result`, `UnfitFn.gives`
- **[25.12]** Something that is not data is folded, or the fold is given something that is not
  a function. · `Drops.fold_value`, `Drops.fold_fun`
- **[25.13]** What the function is given during the fold does not fit its domain.
  · `Drops.fold_needs`, `needsV`
- **[25.14]** The function of a fold drops something on data of its own domain, or gives
  something that is not data for it. · `Drops.fold_handler`, `Drops.fold_result`
- **[25.15]** Data given to a function that wants other data is dropped; a function that
  takes less than a function type asks, or whose result is not of the type it gives, is
  dropped where it is given, before it is called; the identity on a type, given data of that
  type, drops nothing. · `wrong_data_drops`, `narrow_function_drops`, `wrong_result_drops`,
  `identity_keeps`

## 26. Levels in a run

Lean: `EvaluatorLevel.lean`

- **[26.1]** A term moved `k` levels, in the environment moved `k` levels, has the result
  moved `k` levels. · `Eval.shift`
- **[26.2]** It drops something exactly when the term does. · `drops_shift_iff`

## 27. Every run ends with one result

Lean: `EvaluatorEnds.lean`

- **[27.1]** Every term, in every environment, has a result. · `terminates`
- **[27.2]** And only one. · `one_result`

What makes every run end is [23.1]: a function meets a function type as the function restricted
to it, and is never passed on whole.

## 28. Checking

Lean: `Check.lean`

A check is a run in which some inputs are not known exactly: an input of type `T` is
"something within `T`", or, where it may be missing, "something within `T`, or nothing".

- **[28.1]** `V` bounds `v`: data is bounded by bigger data, by data marked known only by
  itself, and nothing by data only when that is `!`; pairs, boxes, alternatives and functions
  part by part, the value of a lambda by the same body in a bounding environment; nothing by
  anything that may be nothing. · `Below`
- **[28.2]** A value within a type that is something is bounded by "something within that
  type"; any value within it, nothing too, by "something within that type, or nothing".
  · `below_type`, `below_type_maybe`
- **[28.3]** In a bounding environment, the result bounds the result. · `Eval.bounded`,
  `check_result`, `check_result_within`
- **[28.4]** A fit that loses something in the run loses something in the check.
  · `lost_below`
- **[28.5]** A check without a drop means a run without a drop: a term that drops nothing in
  an environment drops nothing in any environment that one bounds. · `check_sound`
- **[28.6]** Checking one level up: if the term one level up, in an environment that bounds
  the values one level up, drops nothing, the term drops nothing; and its result bounds the
  lift of the result. · `check_one_level_up`, `check_one_level_up_result`
- **[28.7]** The identity on `T`, given "something within `T`", drops nothing; so it drops
  nothing on any value within `T` that is something. · `identity_checks`, `identity_runs`
- **[28.8]** A result that is certainly something in the check is something in the run.
  · `check_present`
- **[28.9]** A function type is settled where a function is fitted [23.8]. A function that
  fits a function type whose domain is data takes every argument within that domain; and
  restricted to the type it drops nothing on any of them, its result fitting the type of the
  result when that type is known at the fit. · `fit_settles_argument`, `fit_settles`
- **[28.10]** A result type may depend on the argument: `(x :: A) -> R x`, with `R` an
  operation on data, is a relation between the argument and the result, as a type. What it
  gives for something within `A` is not known where a function is fitted, so a function that
  drops nothing fits it there, and the result is settled at the call: given `d`, a function
  whose result is `c` drops something exactly when `c` is not within `R d`.
  · `relation_fits`, `relation_at_call`

## 29. Nothing comes from nowhere

Lean: `Nothing.lean`

- **[29.1]** A value is whole when it is certainly something: data that is not `!`, a pair of
  whole sides, a box of something whole, alternatives one of which is whole, a function.
  What may be nothing is not. · `Val.whole`
- **[29.2]** A value is proper when what it holds is something where the rules rely on it:
  the sides of a pair, what a box holds, the function a restricted function restricts, what a
  function type gives. · `Val.proper`
- **[29.3]** What bounds a value and is whole shows the value whole. · `Below.whole`
- **[29.4]** An argument reaches a function in a value when the part of it that fits the
  domain of that function is not nothing. · `Fed`
- **[29.5]** A fit is void when the value is whole, nothing is lost, and what comes out is not
  whole. · `Void`
- **[29.6]** A whole argument that fits what the functions in a whole value take together
  reaches one of them, unless that fit is void. This is where `&` distributes over `|`.
  · `fed_or_void`
- **[29.7]** A run has a source of nothing when: a variable holds what is not whole and
  proper, an input; `!` is written; an operation or a fold gives nothing, or may; a fit is
  void, in `e :: T`, of an argument, or of the result of a restricted function; and, in a
  check only, a function is given a parameter that may be nothing, a function that may be
  nothing is reached, or some function known only by its type is applied. · `Source`
- **[29.8]** Nothing comes from nowhere: a result that is not whole comes from a drop, which
  is a type error, or from a source of nothing. · `nothing_has_a_source`
- **[29.9]** A check whose result is whole shows that every run it stands for has a whole
  result. So a check that drops nothing and has no source of nothing proves, for every such
  run, that it drops nothing and that its result exists. · `check_whole`, `check_proves`
- **[29.10]** A fold of something is something, when the function gives something for
  something within every piece it is handed. Such a fold is no source of nothing, in a run
  and in a check, so a check shows the result of a loop of unknown length to exist.
  · `fold_something`
- **[29.11]** A fit is void only where a function, somewhere in the value, meets a function
  type with which it does not certainly share an argument [23.4]: in a run, one with which
  it shares none. · `void_apart`, `apart`, `apartFn`, `apartPair`, `apartBox`

## 30. The sets of tuples are data

Lean: `Sets.lean`

- **[30.1]** A value moved `k` levels is its tuples moved `k` levels; `lift` is moving by one.
  · `moved`
- **[30.2]** A fold with any function from values to values: a box is folded inside and then
  given to the function. The pieces it is given, and all it is given. · `foldAtomW`,
  `foldTupleW`, `foldWith`, `givenWith`, `needsWith`
- **[30.3]** The laws of data ask nothing of the function of a fold, so it is closed first:
  all it gives for a part of what it is handed. A function that gives more for more is closed
  already, and with what a function value gives, this fold is `fold` [15.1]. · `up`,
  `up_of_mono`, `foldWith_app`, `foldWith_up_app`
- **[30.4]** The sets of tuples, with `within`, `!`, `&`, `|`, moving levels, `μ` and this
  fold, keep every law of [21.1]. So what is proved of the evaluator in sections 22 to 29 is
  proved of them. · `setsAreData`
- **[30.5]** `,`, `&`, `|` and boxing are operations on them [21.2]; `,`, `|` and boxing give
  something for something [21.5]. · `tupleOp`, `meetOp`, `sumOp`, `boxOp`, `tupleOp_total`,
  `sumOp_total`, `boxOp_total`

## 31. A run gives the term's meaning

Lean: `Known.lean`, `Meaning.lean`

- **[31.1]** What is known is nothing or certainly something. What a known function takes is
  known, and what is known, fitted at a known type, is known. · `known_settled`, `dom_known`,
  `fit_known`
- **[31.2]** Known in, known out: in an environment that is known, the result is known.
  "Something within" and "or nothing" come into a run only through its inputs. · `Eval.known`
- **[31.3]** A first-order term of the evaluator, and the term [20.1] it stands for: a
  variable, a constant that is data, `,`, `&`, `|` and boxing of such terms, `e :: T`,
  `x = v; e`, a lambda and `A -> B` whose domain is a data term, `f a`, `fold f a`, and a data
  term moved some levels. Every parameter holds data. · `Tr`, `DataTm`
- **[31.4]** What a value of a run means, with the sets of tuples as data [30.4]: data means
  itself; alternatives mean the sum; a closure means the lambda [12.1] of its domain and its
  body; `A -> B` means the arrow [14.1]; a function restricted to a type means the lambda on
  what both take, giving what both give. · `Means`, `Fn`, `MeansEnv`
- **[31.5]** Fitting is sharing: a value fitted at a type means `V & T`. A function and a
  function type that take nothing in common fit to nothing, as their meanings share nothing.
  · `means_fit`
- **[31.6]** A run that drops nothing gives what the term means: with the environment meaning
  `ρ'`, the result of `e` means the value [20.1] of the term `e` stands for in `ρ'`. Applying
  a function is `F X` [12.2], a restricted function gives what the function and the type
  both give [14.10]. · `Eval.means`, `Apply.means`, `Run.means`, `Res.means`
- **[31.7]** The fold of a run is the `fold` [15.1] of what the function and the value mean:
  on all the function is handed, its answers in the run are what it means, applied.
  · `means_fold`
- **[31.8]** So a first-order program that drops nothing has, as its result, the set of
  tuples it means. · `run_gives_meaning`, `data_run_gives_meaning`

## Not shown

- [31.6] beyond first-order programs: for a function given to a function, and for the
  record formers of the evaluator [22.11], which [20.1] does not have. There the two differ:
  a function that answers nothing means `!` [12.1], and to a run it is something [22.5]. So
  a record of such a function is `!` in what the term means and a record in the run.
- That a recursive type is recognised by a machine [18].
- [28.9] for a parameter that is a function: that a function fitted where its type's domain
  holds functions drops nothing on every function of that domain. The fit is settled by
  running it on some function of that type [23.8]; that this stands for every function of the
  type is not shown, and neither is [28.5] for an input that is a function known only by its
  type.
