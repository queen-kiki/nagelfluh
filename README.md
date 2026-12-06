# nagelfluh

A small language whose terms denote sets of flat tuples of atoms. A value is a set, its type is a
set one level up, and a function is the set of its steps; checking a program is running it one
level up.

```text
Fruit = lift (#banana | #apple | #berry);
Blendable = Fruit | #chocolate@1;
blender = (recipe :: Blendable*) => smoothie: recipe;
provide blender ((#banana | #apple), #chocolate)
```

gives `smoothie: (#banana, #chocolate) | smoothie: (#apple, #chocolate)`.

The specification is `nagelfluh/SPEC.md` in the lean-playground repository; its Lean model,
`ReducedCore.lean` beside it, is the reference where the text is not precise. The code style is
`.claude/rules/style-rust.md`.

`model/Core` is a newer Lean core: the meaning of terms, an evaluator given as rules, and the
proofs that every run ends with one result and that a check without a finding means a run
without one. `core/` is that core in Rust, the crate `nagelfluh-core`, with its own README. The
code in `src/` does not use it yet.

## Commands

Run every test:

```sh
cargo test
```

Run the tests of the new core:

```sh
cargo test -p nagelfluh-core
```

Build the Lean core, in `model/`:

```sh
lake build
```

Run a file and print what it provides, with its findings:

```sh
cargo run --bin nf -- examples/hello_world.nf
```

Format files in place:

```sh
cargo run --bin nf -- fmt examples/hello_world.nf
```

Read terms at a prompt; `:t term` prints a term's checked type, `name = term;` defines a name:

```sh
cargo run --bin nf
```

Serve the language server over standard input and output:

```sh
cargo run --bin nf-lsp
```

## The repository

```text
src/kernel/    terms and atoms, the formers, programs, closures, application, checking, findings
src/modules/   the arithmetic: the core operators and the math intrinsics
src/native.rs  a module made in Rust: builtins and definitions
src/host.rs    where modules come from, their cache
src/parse/     text to programs and back, the formatter, the outline
src/editor/    the checked projection the language server reads
src/language/  the language server
src/bin/       nf, nf-lsp
modules/       the standard library, std.nf and math.nf
examples/      hello_world.nf: blenders
tests/         one target per file; the set model in tests/support
core/          the crate nagelfluh-core: the new core, from the Lean core
model/         the Lean core, model/Core, and the earlier model and SPEC
```

The kernel depends on nothing else in the crate. `native` knows the kernel's `Primitive`;
`modules` builds builtins from it, and the native module `math`. `parse` and `host` call each
other: a file's `use`s load through the host, which parses the files it serves. `editor` sits on
`parse` and `host`, `language` on `editor`. Extension points: a new `Symbol` with its hooks, and a
module, native or a file, given to a `Host`.

## The algebra

A term denotes a set of flat tuples of atoms (SPEC sections 1 to 8). The formers normalise: a
term is a sum of alternatives, each a flat tuple of atoms, none covered by another
(`src/kernel/algebra`).

| written | file | denotes |
|---|---|---|
| `#x`, `#x@n` | `named.rs` | a name, on level 0 or on level n |
| `a, b`, `()` | `tuple.rs` | concatenations; flattened, distributed over sums |
| `a \| b`, `!` | `sum.rs` | union, first written first; `!` is nothing |
| `1.5`, `Num`, `Int` | `number.rs` | number literals by their bits; `Num` holds every literal of its level, `Int` the whole ones |
| `"a"`, `Text` | `text.rs` | text literals and their base type (`literal.rs` holds what the kinds share) |
| `lift a` | `lift.rs` | every atom one level up; `lower_normal_form` is its inverse, atom by atom; what lifts to itself lowers to itself |
| `e :: T` | `of_type.rs` | whether `lift e` is within `T` [5.1] |
| `{a}` | `boxed.rs` | one box per alternative |
| `l: e`, `t.l`, `t.l@n` | `label.rs` | `l: e` is `{l@n, e}`; `t.l` the rest of every box that starts with `l` |
| `t.i` | `project.rs` | the atom at position `i` of each alternative |
| `Atom`, `Atom@n` | `atom.rs` | any one atom, or any one on level n |
| `T*`, `Any` | `repeated.rs` | every run of atoms each within `T`; `Atom@n*` is the universe of level n, `Any` is `Atom*` |

`alternatives.rs` is the view everything else reads: `alternatives(term)`, `covers` (one
alternative covering another, each atom of the wider one covering a run of the narrower one),
`within` and `same`. A normal form has at most `MAX_ALTERNATIVES` (1024) alternatives; more is
`AlgebraError::TooManyAlternatives`. `level.rs` gives the levels of the names in a term.

Any node that is neither a tuple nor a sum is an atom: a `Symbol`
(`src/kernel/machinery/term.rs`). A kind of atom states, in its own file, how it prints, lifts
and lowers, what it holds as a type, the runs it covers, the part of it within a domain, whether
it is on a level, and for a run type its content and the level of a universe. `within` is "the
kernel can show it": exact on terms without functions; `false` never means "shown false".

## Functions

A `Program` (`src/kernel/functions/program.rs`) is a term still to be computed: a de Bruijn
variable, a constant, a value captured by a function, or a former applied to programs; `Define`
binds a value directly, `At` marks where a part was written. `up` lifts every constant and every
lambda domain (SPEC 13), and `down` undoes it. What only records how a program was written (a
name, a lambda's scope, a place) is `Written`, which equality ignores.

- `evaluation.rs`: `evaluate(program, environment)` gives the normal form. Each application spends
  one of `MAX_APPLICATIONS` (10 000); the steps of `fold` have a budget of their own,
  `MAX_UNROLLED_APPLICATIONS`. Running out is `EvalError::DidNotFinish`.
- `closure.rs`: a lambda's value. Its body is closed over what it reads from outside
  (`Program::closed`), so functions written alike that read equal values are equal; a captured
  input or definition outside every function prints by its name, anything else by its value. A
  closure covers another that is equal, that is its body on a narrower domain, or that it holds
  as an arrow. It lifts and lowers with its domain, its body by `up` and `down`.
- `apply.rs`: `F X` applies each alternative of `F` and sums [9.6]; a closure runs its body on the
  part of `X` that fits its domain, as one whole value [13.3].
- `fitting.rs`: that part, the largest part of `X` whose lift is within the domain (SPEC 10).
  Where it cannot be computed the alternative is kept whole and the fit is unknown.
- `side_by_side.rs`: a tuple of functions applied to each cut of the argument [9.17].
- `function_type.rs`: `A -> B` is the value of `(_ :: lift A) => B`; `dom` and `cod`.
- `fold.rs`: `fold f x` folds nested boxes bottom up; `nat n` is a chain of n boxes, at most
  `MAX_UNROLL` (1024).
- `within.rs`: `within a b` as a function, `#true` or `#false` per alternative of `a`.
- `builtin.rs`: a builtin is an atom in function position computing a host's `Primitive` on
  numbers; on types it gives the type.

`check(program, types)` (`check.rs`) runs `up program` on the types of its givens: the result is
a type of its value [13.8]. `run` and `check` record findings (`findings.rs`) at the nearest place
around where they arise; `run_seen` and `check_seen` also keep the value at each place.

| finding | severity |
|---|---|
| `NothingFits`, `NotAFunction`, `NoCut`, `LabelMissing`, `PastTheEnd`, `MixedLevels`, `WrongWidths`, `CountNotANumber`, `CountNotWhole`, `TooManySteps`, `StepWidens`, `Stopped` | error |
| `PartDropped`, `LabelMissingInSome`, `PastTheEndOfSome` | warning |
| `CannotTell`, `CannotCheck` | note |

`NothingFits` and `PartDropped` carry a `Misfit`: what was not taken, the domain, where the
domain is written, and whether what was not taken is a type, as in a check.

`src/kernel/machinery`: `Term` and `Symbol`; printing a term with its shared parts named once
(`$1`), cut at `MAX_PRINTED` characters; `deep`, through which every walk as deep as a term or a
program grows the stack.

## Modules and the host

`src/modules/` holds the arithmetic: the core operators `add`, `sub`, `mul`, `div` and `neg`, and
the math intrinsics, each computed on `f32` as a shader computes it (`arithmetic_table.rs`). The
standard library is written in nagelfluh, `modules/std.nf` and `modules/math.nf`
(`modules::DIRECTORY`); `math.nf` reads the intrinsics with `native use math;`.

A native module (`src/native.rs`) is made in Rust: a name and its members in order, each a
builtin, a `Primitive` the host computes, or a definition written in nagelfluh, which reads the
core and the members before it. Its value is the record of its members; a definition that fails
is the module's error.

A `Host` (`src/host.rs`) serves modules: the native ones it is given (`with_native`), files given
as text (`with_source`), the `.nf` files of directories (`with_directory`), the standard library
(`with_std`), and the directory of the open file (`serve_beside`). `use m;` is a definition of
`m` whose value is the module's; `native use m;` reads the native side of a module that is also a
file. A file without givens provides its value; a file with givens is a function from the record
of them. A module is evaluated once per host; a file's value is cached by the BLAKE3 hash of its
text and of the modules it uses. A cycle of `use` is `ModuleError::Cycle`. An unbound name that a
loaded module provides says so.

## Surface syntax

`src/parse/` turns text into a `Program` and values back into text.

- `lex.rs` (logos): the tokens; `//` comments are tokens the formatter keeps. `grammar.rs`
  (chumsky): the grammar, written out at its top, into a syntax tree. `e :: T` is the application
  of `(x :: T) => x` to `e`.
- `resolve.rs`: names to de Bruijn indices, else to the environment's values (`core_environment`:
  `Num`, `Int`, `Text`, `Any`, `Atom`, `NatTree`, `unbox`, `fold`, `nat`, `many`, `within` and the
  core operators). `parse_term`, `parse_file`, `parse_line`, and `parse_file_recovering`, which
  keeps what parses around an error.
- `supply.rs`: `evaluate_parsed` runs a parsed program on values of its givens or on their types
  (`Supply::Values`, `Supply::Types`); `evaluate_seen` also keeps the value at each place.
- `print.rs`: a value as syntax, which reads back where it can. A function prints with its body;
  one over types, its domain the lift of what it takes, as an arrow, `(x :: A) -> B` or `A -> B`.
  `print_type` writes a checked type as people read one: the type of a literal as its base type
  (`1@1` as `Num`), a function as an arrow from the type of its parameter to the type of its
  result (`(Num -> Num) -> Num`). The editor, hovers, `nf`'s `:t` and a check's findings show
  types so.
- `format.rs` over `layout.rs` (Wadler's pretty printer): a file written again to `WIDTH` (100)
  columns, its comments kept.
- `render.rs`: errors and findings as text, with ariadne; `message` says a finding in words.
- `outline.rs`: where the parts of a file are written, from the syntax tree alone, also for a file
  that does not parse; `uses_of` finds the uses of a definition.

## The language server

`src/editor/`: `editor_graph` projects a checked file for the language server: a node per given,
definition and the result, with its checked type and the findings in its statement; a
function's parameters; what the file provides and what each place is, a value where no input is
read, else a type.

`src/language/`: a `Document` answers diagnostics, hover, go to definition, symbols, completions
(module members too) and semantic tokens. `server.rs` speaks the protocol over a connection and
formats with the formatter, with the notification `nagelfluh/provided` and the request
`nagelfluh/preview` of its own; `lines.rs` counts places as an editor does (UTF-16).

The binaries: `nf` runs a file (`nf file.nf`), formats files in place (`nf fmt file.nf ..`), or
reads terms at a prompt (`nf`; `:t term` prints its checked type). `nf-lsp` is the language
server over standard input and output.

## Tests

| target | checks |
|---|---|
| `semiring`, `levels`, `boxes`, `universes` | the laws of SPEC sections 2 to 8 against the set model in `tests/support`, with proptest |
| `functions`, `fitting`, `beside` | programs, the fitting part and side-by-side application against the model's interpreter |
| `check` | findings, and that the checked type holds the lift of every run |
| `closed` | functions closed over what they read |
| `arithmetic`, `single` | the arithmetic builtins on values and on types; numbers bit for bit as `f32` computes them |
| `surface` | every construct and boundary of precedence, printing and reading back |
| `modules`, `instances` | the host, native modules, files with givens, the standard library |
| `editor` | the projection and the outline |
| `language_server`, `benchmark` | the server over a connection; one program end to end |
| `scale` | a long chain of definitions and a long fold in time, without overflowing the stack |
| `manifest` | every test file is a target of the manifest |
