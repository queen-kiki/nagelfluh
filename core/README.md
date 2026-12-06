# nagelfluh-core

The core of nagelfluh, written from the Lean core in `model/Core`: data, values, programs,
running and checking. It depends on nothing else in the repository. The parser, the host and
the language server in `src/` still run on the earlier kernel, `src/kernel`.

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
tests/         the set model, the facts of the Lean core on programs, the check theorem
```

`data` knows nothing of functions. `value` knows data and programs, the body of a closure.
`run` knows all of them. A host adds operations on data by implementing `Operation`, and gives
a `Place` to each part of a program it wants findings reported at.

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
| `DoesNotFit` | `e & T` |
| `NotAFunction` | something that is not a function is applied |
| `NotData` | an operation, `T*`, a recursive type or `fold` is given something that is not data |
| `NoSuchBox`, `PastTheEnd` | a label or position is read in a tuple that does not have it |
| `FoldNotSettled` | the fold of a recursive type did not settle |

## Running and checking

`run(program, givens)` runs a program on values. `check(program, types)` runs it one level up,
each given as "some value within its type". Both are one evaluator. With no finding in the
check, no run on values of those types has one, and the checked value bounds the lift of the
run's (`model/Core/Check.lean`, `check_one_level_up`); `tests/check.rs` tries this on random
programs.

Every run ends (`model/Core/EvaluatorEnds.lean`). `MAX_STEPS` bounds how long a host waits.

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
