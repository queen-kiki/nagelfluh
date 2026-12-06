# nagelfluh-core

The core of nagelfluh, written from the Lean core in `model/Core` and its `model/SPEC.md`,
whose rules the code cites as `[section.rule]`: data, values, programs, running and checking.
It depends on nothing else in the repository; the syntax, modules and the language server in
`src/` are built on it.

```text
blender = (recipe :: Blendable*) => smoothie: recipe
```

is, as a program of this crate, a `Lambda` whose domain is `Many` of a constant and whose body
is a `Boxed` variable; `tests/run.rs` runs the whole example (`hello_world`).

## Commands

Run every test of the core:

```sh
cargo test -p nagelfluh-core
```

## The parts

```text
src/data/      sets of flat tuples of atoms: leaves, boxes, the formers, recursive types
src/value/     values: data known or bounded, records and functions; fitting
src/program.rs the formers of the language
src/run/       running and checking: the rule of each former, application, fold
src/findings.rs what a run or a check drops
src/deep.rs    deep walks on more stack
tests/         the set model, the facts of the Lean core on programs, the check theorem,
               and that SPEC, Lean and this crate name the same rules (spec.rs)
```

`data` knows nothing of functions. `value` knows data and programs, the body of a closure.
`run` knows all of them. A host adds operations on data by implementing `Operation` [21.2]:
its name, its result for arguments on level 0, and whether it has a result for all of them. It
gives a `Place` to each part of a program it wants findings reported at, and a name to each
binder (`Written`), which a value keeps for whoever prints it.

## Data

A piece of data is a set of flat tuples of atoms (`model/Core/Value.lean`). An atom is a leaf,
a name, a number or a text on an integer level, or a box, which has an optional label and
holds a tuple. A type is data one level up, written with the same formers.

| written | here | holds |
|---|---|---|
| `!`, `()` | `Data::nothing`, `Data::unit` | no tuple; the empty tuple |
| `#x`, `#x@n`, `1.5`, `"a"` | `Data::leaf` | one leaf |
| `a \| b`, `a, b`, `a & b` | `sum`, `tuple`, `meet` | union, every concatenation, what both hold |
| `{a}`, `l: a` | `boxed` | a box around each tuple |
| `t.l`, `t.i` | `got`, `projected` | what the boxes labelled `l` hold; the atom at position `i` |
| `T*` | `many` | every run of the single atoms of `T` |
| `lift a` | `shifted` | every leaf moved by levels |
| `Num`, `Int`, `Text` | `Data::kinds` | every leaf of a kind on a level |
| `Atom`, `Atom@n`, `Any` | `Data::atom`, `atom_on`, `anything` | any single atom, any on level n, any tuple |
| `μ T. d` | `Data::variable`, `Data::recursive` | the least data that is its own description |

Data is written as alternatives, each a sequence of places for one atom of a set or for a run
of atoms of a set (`hedge.rs`). Sets of leaves are closed under union, meet and complement
(`leaf_set.rs`), so "within" between them is exact. A recursive type names itself only inside
a box, and what a box holds is worked out when it is looked at (`recursive.rs`).

`within` is "this can show it": `true` is certain, `false` means not shown. It is exact when
the narrower side is finitely many tuples, which is every fit of a run; between two types it
shows what one alternative of the wider covers (`decide.rs`). `holds_nothing` is exact.

## Values, fitting, findings

A value (`model/Core/Evaluator.lean`, `Val`) is data, known exactly or only bounded by a type;
a pair or a box that holds a function; alternatives; a value "or nothing"; or a function: a
closure, a function restricted to a type, or an arrow type. Every value can be used as a type.

`fit(type, value)` is the part of the value that fits. `lost(type, value)` says the fit loses
something: a part is not taken, or the type is not known exactly. A finding is such a loss
(`model/Core/Evaluator.lean`, `Drops`):

| finding | where |
|---|---|
| `ArgumentDropped` | an argument does not fit the domain; alternatives of functions take what any takes |
| `ResultDropped` | the result of a restricted function does not fit its result type |
| `DoesNotFit` | `e :: T`; `a & b` asks and drops nothing |
| `NotAFunction` | something that is not a function is applied |
| `NotData` | an operation, `T*`, a recursive type or `fold` is given something that is not data |
| `NoSuchBox`, `PastTheEnd` | a label or position is read in a tuple that does not have it |
| `FoldNotSettled` | the fold of a recursive type did not settle |

## Running and checking

`run(program, givens)` runs a program on values. `check(program, givens)` runs it one level up;
each given is its value, which the check keeps known, or its type, which the check knows as
"some value of that type" (`Given`, [20.10]). Both are one evaluator. With no finding in the
check, no run on values of those types has one, and the checked value bounds the lift of the
run's [28.6]; `tests/check.rs` tries this on random programs. A function is checked where it
is applied.

`run_seen` and `check_seen` also give the value each place had. `check_seen` looks into every
function where it is made, on some value of its domain, so that the places in a body that is
never applied are seen too; what that look finds is not kept.

Every run ends [27.1]. `MAX_STEPS` bounds how long a host waits. Deeply nested data and long
programs are walked through `deep` and dropped part by part, so they do not overflow the
stack.

## Where the crate goes beyond the Lean rules

- `,`, `|` and boxes are the formers of data when their sides are data, and make a record or
  alternatives when a side holds a function. The Lean evaluator has these as separate formers.
- Reading a label, a position, or opening a box in data is a place where a tuple can be
  dropped. The Lean rules have these places only for records.
- `fold` folds finitely many tuples one by one, exactly. A type is folded as a whole and a
  recursive type round by round, which gives a bound; findings are those of the calls that
  arise. The Lean rule asks more: that the function drops nothing on any data of its domain.
- `within` between two types can fail to show what is true. A check then reports a finding
  that a complete decision would not.
- `a | !` is `a`, also when `a` is a function.
- What holds no function, applied, is found once, as `NotAFunction`; the rules also count its
  argument as dropped [25.6], [25.7].
- An operation of a host may say it has no result for some arguments, such as vectors of
  different widths; that is an `ArgumentDropped`. In the Lean rules an operation has a result
  for everything.
