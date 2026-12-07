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

> **Ahead of the Lean model.** On the rules of functions this crate does what the Lean core
> and `model/SPEC.md` do not say yet; there the code, not the SPEC, says what nagelfluh does:
>
> 1. `!` is failure: a term whose value is nothing, or that a check cannot show to be
>    something, is a `Nothing` finding where it arises, in a run and in a check.
> 2. In a check a function is checked where it is written: its body runs on something of its
>    domain. Not when the domain is not known exactly, when it is `Any` (such a function is
>    checked at each use), or when the body is one operation of the host.
> 3. `e :: T` on a function is a test. At a plain `A -> B` the function stays as it is; it is
>    restricted to the type only at a function type whose result depends on the argument.
> 4. Alternatives of functions applied to an argument that is not known, each giving data, give
>    the join of their results as one piece of data.
> 5. Some function of a type, applied to something, gives something of the result type.
> 6. `fold` over a type is typed in one pass: a box met again inside itself counts as what the
>    function gives on all it takes.
> 7. `tests/check.rs` states one property: when the check finds nothing, the run finds nothing,
>    its value is something, and the checked value bounds its lift.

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
src/run/       running and checking: the rule of each former, application, fold, and
               whether a function keeps the contract of a function type
src/findings.rs what a run or a check finds
src/deep.rs    deep walks on more stack
tests/         the set model (data.rs), types against membership (types.rs), the facts of
               the Lean core on programs (run.rs), the check theorems on random programs
               (check.rs), and that SPEC, Lean and this crate name the same rules (spec.rs)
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
| `math.above x`, `math.below x` | `beyond` | the numbers after a number, or before it, on its level |
| `Atom`, `Atom@n`, `Any` | `Data::atom`, `atom_on`, `anything` | any single atom, any on level n, any tuple |
| `μ T. d` | `Data::variable`, `Data::recursive` | the least data that is its own description |

Data is written as alternatives, each a sequence of places for one atom of a set or for a run of
atoms of a set (`hedge.rs`). Sets of leaves are closed under union, meet and complement
(`leaf_set.rs`); the numbers in one are runs in the order of numbers (`ranges.rs`), so what is
larger than a number is data like any other. A label is written (`LabelName::Written`) or a seal
(`LabelName::Sealed`), a label no source text can write; the surface makes seals for keys. The rules
treat both alike. A recursive type names itself only inside a box, and what a box holds is worked
out when it is looked at (`recursive.rs`).

`within` and `holds_nothing` are exact [18.3]. `within` first looks for what one alternative
of the wider data covers, which shows most of what is true at once (`decide.rs`). Where that
shows nothing, one alternative is read place by place against all of the wider data, as two
machines read a tuple together, and what a box holds is decided the same way (`include.rs`).
Nested data asks the same question about what its boxes hold at every layer; `within` and `&`
answer each once, so their work keeps step with the size of the data. One `within` has
`MAX_STATES` states for all it asks; past that it stops with an error.

## Values, fitting, findings

A value (`model/Core/Evaluator.lean`, `Val`) is data, known exactly or only bounded by a type;
a pair or a box that holds a function; alternatives; a value "or nothing"; or a function: a
closure, a function restricted to a type whose result depends on the argument, an arrow type,
or some function of a type. Every
value can be used as a type. Data that is not known is something within its bound; what may be
nothing is "or nothing".

`fit(type, value)` is the part of the value that fits. A function fitted at `A -> B` stays as
it is; at a function type whose result depends on the argument it is restricted to the type,
which takes what both take. Either is nothing where function and type share no argument.
`lost(type, value)` says the fit loses something: a part is not taken, or the type is not
known exactly.

A function type is a contract, tested where a function is fitted (`run/contract.rs`): given
something the type takes, the function must take it, drop nothing, and give what the type of
the result takes. Where the type of the result depends on the argument it is not known there;
the function stays restricted to the type, and its result is checked at each call.

A finding is a value that does not fit (`model/Core/Evaluator.lean`, `Drops`, `Unfit`), a value
that may be nothing, or a warning:

| finding | where |
|---|---|
| `ArgumentDropped` | an argument does not fit the domain; alternatives of functions take what any takes; a function given where a function type is wanted does not keep its contract |
| `ResultDropped` | the result of a restricted function does not fit its result type |
| `DoesNotFit` | `e :: T`, also for a function that does not keep the contract of `T`; `a & b` asks and drops nothing |
| `AppliesConstant` | a warning, nothing dropped: something with no function in it is applied, and gives itself |
| `NotData` | an operation, `T*`, a recursive type or `fold` is given something that is not data |
| `NoSuchBox`, `PastTheEnd` | a label or position is read in a tuple that does not have it |
| `Nothing` | a term is nothing, or cannot be shown to be something: `!` is failure |

## Running and checking

`run(program, givens)` runs a program on values. `check(program, givens)` runs it one level up;
each given is its value, which the check keeps known, or its type, which the check knows as
"something of that type" (`Given`, [20.10]). Both are one evaluator. With no finding in the
check, no run on values of those types has one, and the checked value bounds the lift of the
run's [28.6]; and since a value that may be nothing is a finding, the value of every such run
is something. `tests/check.rs` tries this on random programs: with data as the given, with a
recursive type folded, with a function as the given, run on a function fitted at its type, and
with givens on several levels. `tests/types.rs` tries `within`, `&` and `|` on random types
against membership.

In a check a function is checked where it is written, its body run on something of its
domain, when that domain is known exactly and is not `Any`; a function that takes anything is
checked where it is applied. It is checked again where it is applied and where it is fitted at
a function type. Alternatives of functions applied to an argument that is not known give, when
each gives data, the join of their results as one piece of data (`run/apply.rs`). Some function
of a type, applied to something, gives something of the type of the result.

`run_seen` and `check_seen` also give the value each place had. `check_seen` looks into every
function where it is made, on some value of its domain, so that the places in a body that is
never applied are seen too; what that look finds is not kept.

Every run ends [27.1]. `MAX_STEPS` bounds how long a host waits. `run_until`, `check_until` and
`check_seen_until` take a `Stop`, which another thread sets to end the run with
`EvalError::Stopped`. Deeply nested data and long programs are walked through `deep` and dropped
part by part, so they do not overflow the stack.

## Where the crate goes beyond the Lean rules

- `,`, `|` and boxes are the formers of data when their sides are data, and make a record or
  alternatives when a side holds a function. The Lean evaluator has these as separate formers.
- Reading a label, a position, or opening a box in data is a place where a tuple can be
  dropped. The Lean rules have these places only for records.
- `fold` folds finitely many tuples one by one, exactly. A type is folded as a whole, in one
  pass: each set of boxes is handed to the function as "some box of these", and a box met
  again inside itself, as in a recursive type, counts as what the function gives on all it
  takes. That gives a bound; findings are those of the calls that arise. The Lean rule asks
  more: that the function drops nothing on any data of its domain. The fold of something is
  something when the function gave something for something within every piece it was handed
  [29.10]; of a value that is not known, the function is handed something within each piece,
  so the bound may be larger than the Lean rule's.
- Whether a closure keeps the contract of a function type is asked once for the two, and
  the answer kept.
- A label or a position read in data that is not known, where a tuple is dropped, gives what
  is left "or nothing".
- `a | !` is `a`, also when `a` is a function.
- A tuple applied gives each part the whole argument, `(f, g) z = (f z, g z)`; data and a box,
  labelled or not, are constants and give themselves, or nothing when the argument is nothing.
  What holds no function, applied, is found once, as the warning `AppliesConstant`. The Lean
  rules make these nothing and count the argument as dropped [12.7], [12.8], [25.6].
- `a | a` is `a` for any value, functions too [2.6].
- An operation of a host may say it has no result for some arguments, such as vectors of
  different widths; that is an `ArgumentDropped`. In the Lean rules an operation has a result
  for everything.
