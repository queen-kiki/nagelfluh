# nagelfluh

A small language whose terms denote sets of flat tuples of atoms. The specification is
`lean-playground/nagelfluh/SPEC.md`; its Lean model is the reference where the text is not precise.

## The algebra

A term denotes a set of flat tuples of atoms (SPEC sections 1 to 3). Constructors normalise: a
term is a sum of alternatives, each a flat tuple of atoms.

| former | file | builds |
|---|---|---|
| `x@n` | `named.rs` | `named(name, level)` |
| `a, b`, `()` | `tuple.rs` | `tuple(&[..])`, `unit()`: flattened, distributed over sums, `!` inside gives `!` |
| `a \| b`, `!` | `sum.rs` | `sum(&[..])`, `nothing()`: no repeats, first written first |
| `1.5`, `Num` | `number.rs` | `number(value, level)`, `num_type(level)`; numbers compare by bit pattern |
| `"a"`, `Text` | `text.rs` | `text(value, level)`, `text_type(level)` |
| `lift a` | `lift.rs` | `lift(term)`: every atom one level up |
| `e :: T` | `of_type.rs` | `of_type(e, t)`: `lift e` within `t` |
| `{a}` | `boxed.rs` | `boxed(term)`: one box per alternative; `{!}` is `!`, `{}` the empty box |
| `l: e`, `t.l` | `label.rs` | `field(name, level, e)` is `{name@level, e}`; `get(term, name)`: the rest of every box starting with `name` on any level, summed |
| `Atom`, `Atom@n` | `atom.rs` | `atom_any()`, `atom_at(n)`: any one atom, on any level or on level n |
| `T*` | `repeated.rs` | `repeated(t)`: every run of atoms each within `t`; `univ(n)` is `Atom@(n+1)*`, every tuple whose atoms are all on level n + 1, so `e :: Atom@(n+1)*` when every atom of `e` is on level n |
| `t.i` | `project.rs` | `project(term, i)`: the atom at position `i` of each alternative, summed |
| `t.l@n` | `label.rs` | `get_at(term, name, n)`: as `get`, for labels on level n only |
| `Any` | `repeated.rs` | `anything()`, `Atom*`: covers every run of atoms on any level; lifts to itself, on no level; the domain of `x => e` |

`levels(term)` (`level.rs`) gives the levels of the names in a term at any depth, each atom
stating its own through the hook `Symbol::levels`; a label `l: e` takes its level from it.

A literal is an atom with a value and a level; the base type of its kind holds every literal of
that kind on the base type's own level, so a literal on level n has the base type on level n+1.
`literal.rs` holds what is common to the kinds; a new kind is one `LiteralKind` in its own file.
A literal prints with `@n` when its level is not 0, a base type when its level is not 1.

`alternatives.rs` is the view the rest reads: `alternatives(term)`, `covers` (when one
alternative covers another: the narrower atoms divided into runs, one per wider atom, each
equal, held, as a base type holds its literals, or covered as a run, as a universe covers atoms
on its level), `within(a, b)` and `same(a, b)` (within both
ways; `==` on terms is structural and depends on the order of a sum). A normal form has at most
`MAX_ALTERNATIVES` (1024) alternatives; more is `AlgebraError::TooManyAlternatives`, naming the
former and the part. Any node that is neither a tuple nor a sum is an atom, so a new kind of atom
is a new `Symbol`; it states its own lift (`Symbol::lift`), what it holds (`Symbol::holds`), the runs it
covers (`Symbol::covers_run`) and its level (`Symbol::on_level`). Projection and label lookup
do not look inside a universe: one that meets a universe returns
`AlgebraError::MeetsUniverse`, since its result cannot be exact.
`within` is "the kernel can show it": exact on terms without functions, and between two
functions it shows equality and the arrow case only; `false` never means "shown false".

## Functions

A `Program` (`program.rs`) is a term still to be computed: a variable (de Bruijn), a constant
normal form, or a former of SPEC section 13 applied to programs; the formers are a closed list,
so it is an enum. `evaluate(program, environment)` (`evaluation.rs`) gives the normal form; each
application spends one of `MAX_APPLICATIONS` (10 000), shared with the evaluations `within`
makes, and running out is `EvalError::DidNotFinish`. `Program::up` lifts every constant and every
lambda domain.

A lambda's value holds no environment: `Program::closed` fills each variable its body reads from
outside in as `Program::Captured`, so the body reads only its parameter wherever the function
goes, and functions written alike that read equal values are equal. A captured value prints as the
name it was read by when that name is an input or a definition outside every function (one value
in a run, `Names::fixed`), else as the value: `make #a` prints `(y :: #c@1) => (#a, y)`.

## Checking

`Program::at(place, program)` marks a program with a `Place`, an identifier its builder chooses.
`run(program, values)` (`check.rs`) evaluates and records `Finding`s (`findings.rs`): at each
application the fit of the argument to the whole function position, at each projection and label
lookup what is missing, each with the nearest place around it (inside a function's body, the
places of the body). One finding per place and kind; none where an input is `!`. Where the kernel
hits a limit (a universe to cut or to project through) the run records `CannotCheck` and goes on
with a larger value; an error that stops it is `Stopped`. `check(program, types)` is `run` of
`up program` on the types of the givens [13.8].

Beyond the formers of SPEC section 13 a program has `Field` (`l: e` on the level its content is
on, the lowest when it is on several), `GetAt` (`t.l@n`), `Ascribe` (`e :: T`, the
part of `e` that fits `T`; nothing fitting is `NothingFits`, a part dropped is not reported) and
`Define` (`x = v; e`, the value bound directly, so `!` does not make the body `!`). `up` raises
the fixed levels of `Field` and `GetAt` by one.

| finding | severity |
|---|---|
| `NothingFits`, `NotAFunction`, `NoCut`, `LabelMissing`, `PastTheEnd`, `Stopped`, `ParameterNotKnown`, `NotOneNumber` | error |
| `PartDropped`, `LabelMissingInSome`, `PastTheEndOfSome` | warning |
| `CannotTell`, `CannotCheck`, `HoleExpects` | note |

| former | file | builds |
|---|---|---|
| `(x :: D) => e` | `closure.rs` | a `Closure` atom: domain and closed body; lifts to domain lifted, body `up` |
| `F X` | `apply.rs` | `apply(f, x)`: each alternative of `f` on its own, summed; a closure on the alternatives of `x` that fit, as one value; `()` on an argument holding `()` is `()`; another atom gives `!`; a tuple of functions side by side (`side_by_side.rs`): each cut of the argument into what the first takes and what the rest take |
| fit | `apply.rs` | `fits(closure, x)`: `Fit::All`, `Nothing`, `Part` or `Unknown` |
| `A -> B`, `dom`, `cod` | `function_type.rs` | `arrow(a, b)` is the closure of `(_ :: lift A) => B`; `dom` the written domain, `cod` the lifted body on the domain |

The fitting part (`fitting.rs`, `part(x, d)`) is the largest part of `x` whose lift is within
`d`, built pair by pair of alternatives: covered whole, the domain one level down (`lower`,
a hook on `Symbol`), position by position, a box against a box and a function against a
function through `Symbol::part_within`. Where the kernel cannot compute it (a universe that
would have to be divided, a box holding one, a function that neither fits an arrow nor shares
no argument with it) it keeps the alternative whole and marks the part inexact; `fits` then
answers `Fit::Unknown`. The kernel's results are then larger than the model's.

A sum drops an alternative covered by another, in either order of writing. Terms print in the spec's notation; `,` binds tighter than `|`.

## Unknowns

`unknown.rs`: an `Unknown` atom stands for one value of a type atom not known yet (an input of a
program that does not exist when it is evaluated); two are the same atom when their identities
are equal. It lifts to its type atom, so running a program on unknowns is the staged form of
running it on values, and `u :: T` holds by the ordinary rule. `unknowns(type, identities)` builds
the value of an input of a type from its single alternative, atom by atom: a base type gives a
fresh unknown, a name or literal one level up its value, a box the box of the unknowns of its
content (`Symbol::as_input`); anything else is `UnknownError`. `Identities` hands out the
identities. `substitute(term, values)` fills values in by identity and normalises again; it goes
into boxes and the domain and environment of closures, not into their bodies.

An unknown fits a domain atom that is or holds its type, none that shares nothing with it; against
a narrower one the part is unknown (`Fit::Unknown`, `CannotTell`) and it is kept whole
(`fitting.rs`, `lift_is_own`). `tests/unknowns.rs` checks staging: with no finding on unknowns,
filling in gives the run on values; in general the run on values is within it; the lift of the
staged value is within the checked type where the staged run could tell.

## Builtins

A builtin (`builtin.rs`) is an atom in function position computing a `Primitive` the host
provides: a name, an arity, whether it is componentwise, the result width for argument widths,
and a computation on numbers. It is curried; each argument is a flat tuple of numbers, its domain
`Num*` on the argument's level, where `T*` (`repeated.rs`, no surface spelling) covers every run
of atoms each within `T`. Per component (or per whole vector when not componentwise): literals
compute to a literal on their level; a base type among them gives the base type on that level;
otherwise the result is a `Computed` unknown (`computed.rs`) holding the primitive, its argument
atoms and, for a vector result, its component. It lifts to `Num` one level up, so
`lift (op v)` is `op (lift v)`. Atoms on several levels are `MixedLevels`, widths the primitive
does not take `WrongWidths`; both errors, both give `!`. `substitute` computes a computed unknown
again once its parts are known. A computed unknown is interned (`intern.rs`, `Symbol::INTERNED`):
one node per value, in a process-wide table that holds its nodes weakly, so two built from the
same parts are the same node and equality of computed unknowns is a comparison of addresses. A
primitive is one instance (`Arc`), not a name: two modules with a constant of one name
give different nodes, and the core's arithmetic is built once per process. A builtin's `dom` is `Num*`; its `cod` is `Any`; a tuple of
builtins is not applied side by side.

`builtin/` bridges a `nagelfluh_module::Module`'s declarations to values by their shape: a base
type is an `OpaqueType` atom on level 1 (`kernel/opaque.rs`, holding no literal, printed bare; its
values are unknowns of it); a constant over numbers and values of base types (`Type::Named`, the
base type of that name among the module's members and those of the modules it requires) is a
builtin: with a number result when it has a CPU realisation or the host supplies it, with a result
of a base type when it has a `track` realisation. Its `widths` (else its declared widths, a value
of a base type or a function one atom) give the result width. A parameter that is a function
from numbers to numbers (`Primitive::parameter_function`, its `FunctionShape` how many it takes
and gives) takes its argument whole. Once the builtin holds every argument, each function among
them is opened (`kernel/opened.rs`): applied once to fresh unknown numbers, the value and the
fresh numbers kept in an `Opened` atom, so the result is a computed unknown holding the function
as data; a function that does not give as many numbers is `NotOneNumber`. On types the function
is applied to `Num` and counts as `Num`. A builtin whose other arguments have no level cannot
tell types from values and opens on values. A constant with a `filter` realisation is such a
builtin that says it is a filter (`Primitive::filter`). Numbers cross the interface as `f64`. The arithmetic table's functions are `f32`
functions, as the shader computes: `modules/arithmetic.rs` rounds the arguments to `f32` and
widens the exact result, so a constant folded by the kernel, a node computed per frame on the
CPU and the same node in WGSL are one number (`tests/single.rs`, bit for bit against Rust's
`f32` functions).

A parameter of a base type (`Primitive::parameter_type`) takes one value of it: its domain is
that type on the argument's level, so a number or a value of another base type does not fit
(`NothingFits` at the application). A result of a base type (`Primitive::result_type`) is never
computed by the kernel: on unknowns it is a computed unknown of that type, on types the type.
`modules/arithmetic.rs` builds the arithmetic module from the table `modules/arithmetic_table.rs`
(name, kind, CPU function, WGSL); `core_environment()` holds its builtins.

## Iterate

`iterate n f z` (`kernel/iterate.rs`) applies `f` to `z`, `n` times; an atom in function
position curried over three arguments, in `core_environment()`. It stays a kernel atom: it is
recursion, a former of the calculus that lowering turns into a loop, not something a host
computes. By what the count is:

- a number literal, whole and not negative: unrolled through the ordinary application, at most
  `MAX_UNROLL` (1024) steps; above, `TooManySteps`; not whole or negative, `CountNotWhole`;
- `Num` (checking): the type of the state after any number of steps. `z` when `f z` is within
  it; else `z | f z` when `f` takes it whole and `f (z | f z)` is within it; else that with its
  number literals taken to `Num`; else `StepWidens` at the application. A wider argument gives a
  wider value, so a type `T` holding `z` and `f T` holds every run's state;
- a number not known yet: a loop (`kernel/looped.rs`). The state must be numbers through boxes
  and labels (`LoopStateNotNumbers`); the kernel applies `f` once to fresh unknowns in the
  state's shape, which must come back (`LoopShapeChanges`), and the value is the state with each
  number a `LoopOutput`: count, initial state, body and the fresh unknowns, interned.
  `substitute` unrolls it once the count is a known whole number.

`tests/iterate.rs` checks the three behaviours, the findings, and staging through a loop. A
known count unrolls on a budget of its own, `MAX_UNROLLED_APPLICATIONS` (2^20), not the one of
`MAX_APPLICATIONS`; a `Program` drops without recursion, so deep programs do not overflow.

## Features, filters and knobs

- A feature of a track (`track.rms`, `track.mel_2`) is a constant the host supplies: a builtin
  whose `Primitive` says `supplied`, which never computes, also not on literals, and gives a
  computed unknown of the feature and the time. `modules/track.rs` declares the features named by
  its caller and the filters.
- A filter (`track.smooth seconds signal time`, `track.envelope attack release signal time`) is
  a builtin with a function parameter, the signal, which is opened on a fresh unknown time; the
  value is a computed unknown of the filter's numbers, the opened signal and the time read. Its
  numbers must be literals or knobs (`Primitive::parameter_known`, `ParameterNotKnown`
  otherwise); a signal that does not give one number is `NotOneNumber`. On types it is `Num`.
- A knob (`kernel/knob.rs`, `knob 0.3 (min: 0.1, max: 0.6, step: 0.01, unit: "s", label: "size")`)
  is its own atom, identified by where it is written, holding its written value and the settings
  as a record. It lifts to `Num` and never folds.
- A hole (`kernel/hole.rs`, `_`) fits any domain, all of it, and notes the domain at its place
  (`HoleExpects`, taken down to a type of values); when checking it then stands for the type
  expected there. A program with holes is checked, not lowered: `CompileError::Open` lists each
  hole's span and expected types.

## Machinery

The general machinery of terms (`src/kernel/`):

- `Term`: a `Symbol` with its `Children`. The set of symbols is open; a former is a symbol in its
  own file.
- `Param`: a variable as a de Bruijn index, and substitution (`Term::replace`).
- `Elim` and `Intro`: an elimination paired with the symbol it eliminates.
- `evaluate_term`: strict evaluation of terms by environments, with values shared by address in a session.
- Printing with sharing: a subterm reached twice prints once, as `$1`, after the root; cut at
  `MAX_PRINTED` characters.
- `Hint`: a name and a source span, ignored by equality.

## Modules

```text
use sdf;
use track;
open given (p: (Num, Num, Num), t: Num);
provide sdf.sphere p (0.5 + 0.1 * track.smooth 0.1 track.rms t)
```

`open t;`, at the top level or in a body, is a definition `l = t.l;` per label of `t`, when `t`
is a record written out or a `given` of one; a label that is also a top-level name is
`DefinedTwice`, and a term whose labels are not written in it an error at the term. The outline
has a definition per label, `opened`, whose statement is the `open`.

`use m;` at the top of a file is a definition of `m` whose value is the module's; members are
read as `m.label`, nothing comes into scope unqualified, and top-level names are unique among
uses and definitions. A file without givens provides its value, usually a record; definitions
above `provide` are private. A file with givens is a function from the record of them:
`bulb (power: 8.0)` applies the file whose given is `given (power: Num)`; a wrong or missing
label does not fit its domain. Givens are by label: two `given`s sharing a label are one input
and must state the same type (`GivenConflict` at the second); the inputs of a file are its
labels in order of first appearance (`Parsed::givens`, each with its label).

`host.rs`: a `Host` is constructed with native modules, explicit sources and directories, and
serves those only. It answers a name with a native module, a file's text, or nothing:
`SyntaxError::UnknownModule` at the name, with the names it knows. A module is evaluated once
per host and its value shared; a file's value is cached by the BLAKE3 hash of its source and of
the keys of the modules it used, so an edited module, or one using an edited module, is loaded
again (`Host::loads` counts). A cycle is `ModuleError::Cycle` naming it. A module's program is
taken without its places, so a finding inside one of its functions is reported where it is
applied. A native module without givens is a record of its declarations as bridged (an
uncurried constant as a function from the record of its parameters to its builtin applied to
them in order); its
definitions are parsed as terms with the members before them and those of the modules it
requires in scope. A native module that declares givens is a function from the record of them,
as a file with givens is: its definitions are a file whose givens are the module's, and
everything it offers, constants and definitions alike, is a member of the record it gives
(`a = audio (audio: in.sound); a.rms in.t`, `b = beat (beats: in.beats); b.beat_phase in.t`).
A name served both as a native module and as a file is the file, and what the file provides is
the module; `native use name;` is the native side of `name`, in that file or another
(`crates/render/src/module.nf`). A module
may provide a record `canvas_style` with, per type it provides, how the type looks in an editor:
`canvas_style = (Curve: (colour: #green, preview: #curve))`. `canvas_style.rs` reads it for the
modules a program uses and those they use: `colour` is a name of the editor's palette, `preview`
one of `Preview`.
One rule, because a value is a function or a record, not both. A module requiring it sees its
constants, which need no given. What does not map is `Host::unmapped`. `Host::members` lists
the labels of a module's value, or of the record a module with givens gives, for an add menu;
`Host::givens_of` its givens and `Host::constant_of` a constant of it; `Host::is_type` says
whether a member is a type. `Host::serve_beside(scene)` also serves the directory of the open
scene, without the scene itself. An unbound name a native module or a file loaded so far provides says so
(`Unbound::provided_by`); a file not loaded is not read for it. `modules/sdf.nf` (served from `modules::DIRECTORY`) holds signed distance functions, rotations and a
smooth minimum. `modules/math.nf` names the types `Vec2`, `Vec3` and `Vec4` and the numbers `pi` and `tau`;
`modules/std.nf` provides it as `std.math`. `type_names.rs` collects the types the
used modules provide under labels, at any depth; the editor's graph shows a checked type that is
exactly one of them by that label alone. `tests/modules.rs` checks all of this.

The outline (`parse/outline.rs`) reads an operator as a call of the environment's name on its
operands (`Call::symbol` is the operator as written), so the editor's graph has a node for every
application down to the last operator; a node says what it reads anywhere inside (`reads`,
`reads_parameters`). Tuples written out and projections are not calls.

## Scenes

A scene is a file whose value, run on unknowns of its givens, is one number, a distance, or
one value of a base type a module's constant computes (a picture). An input may be a record of
numbers; its source gives them in the order written. A distance:

```text
open given (p: (Num, Num, Num), t: Num);
provide length p - (0.5 + 0.1 * sin t)
```

`scene::compile(source, sources, host)` parses with the modules of `host`, checks (`Supply::Types`; errors stop it, warnings and
notes come back in `Compiled::findings`), runs the program on unknowns, and lowers the value. Each
input is a label over numbers; the caller's `Source` per label says the name its numbers
are read by, their count and their `Stage`. `sources_of(module)` reads them from a module's
givens; `modules::scene` declares `p` per pixel (the WGSL parameter `p`) and `t` per frame. `compile_in`
takes an environment in place of the core's.

- `value.rs`, the seam: what lowering sees of a value (a number, a tuple, an input, a computed
  node, a number of a loop; a function, a sum or anything else is an error that says what it is).
- An input of a base type (`given (sound: data.Sound)`) is one unknown of it; the caller binds
  its label to a source of width 1 at the track stage (`CompileError::HandleStage` otherwise).
  Lowering makes it, and every computed unknown of a base type, a whole-track value: a
  `TrackSource` in `Residual::handles` (an input by its source, or a constant applied to constant
  numbers and earlier handles, `LowerError::NotPerEdit` for other numbers), made once per
  structure, read through an `Op::Handle` node. A primitive reading a handle (`data.read`) is at
  least frame stage; read at a pixel time it is `TimeOfPixel`.
- `residual/`: the residual program as plain data, a DAG of constants, inputs, primitives, tuples
  and components, each node with a width and a stage, the latest of its children's. A value
  shared by address is lowered once and nodes are hash-consed, so equal computed nodes are one.
  A loop is `Op::Iterate` over its count and initial state, its body nodes over
  `Op::LoopState` nodes, its numbers `Op::Component`s of it; `Program::scopes` says which loop
  body a node is in. Loops run per pixel. `Residual::names` gives, for the nodes a top-level
  definition's value is, the first such definition's name: the scene is run once providing a
  record of its result and its definitions, so a definition's value is the very term lowering
  meets.
- A function a constant is given (`View::Opened`) is lowered once, over pixel inputs of its own
  (one parameter named `x`, as wide as the function takes numbers), into `Program::functions`;
  the constant reads it as an `Op::Function` node. `wgsl::emit_function` gives its WGSL, a
  function of that parameter and the uniforms it reads; an emitted function holds only the pixel
  nodes its result depends on. A filter's signal is not such a function: it is lowered as the
  signal's program.
- A constant whose result is one value of a base type and that has no `track` realisation
  (`Primitive::per_edit`) is an `Op::Primitive` node of the frame stage, as is any primitive
  reading a node that holds no number (`Op::holds_no_number`: a whole-track value, a function,
  such a result); read per pixel it is `LowerError::TimeOfPixel`. `eval::frame`
  (`Residual::frame_made`) computes the frame stage and keeps what such constants make in
  `Frame::made`, each given its arguments as module values; a function comes from
  `wgsl::Functions`, which emits every function of a program once and packs its uniforms per
  frame. A scene's value is one number or one such value.
- Lowering also gives the signals (`Residual::signals`: a filter, its parameters as numbers or
  knobs, a program of `Op::SignalTime` and the features, the knobs it reads) and the knobs
  (`Residual::knobs`: span, written value, `Control`). A feature is `Op::Feature`, a signal read
  `Op::Filtered`, a knob `Op::Knob`, all at least frame stage; a feature or signal read at a pixel
  time is `LowerError::TimeOfPixel`, a signal reading an input `SignalReadsInput`.
- `eval.rs`: the program on the CPU, up to a stage (`Residual::frame_with`,
  `Residual::distance_with`, with `Inputs`: givens, features, tables, knob values; `frame` and
  `distance` with features and signals 0 and knobs as written). A loop runs its body as often as
  its count; a count that is not a whole number of at least 0 gives NaN for every number of the
  state, the run-time form of the kernel's `!`. `tabulate` (`Residual::tabulate`) samples each
  signal's program over a track at `TABLE_RATE` (240 per second), runs its filter, and gives the
  `Tables` read with linear interpolation. `Residual::tabulate_with` first computes the
  whole-track values, in order, through a `TrackMemo` the host keeps across edits: each keyed by
  the BLAKE3 hash of the module and constant and of its arguments (numbers by their bits, handles
  by their own keys, an input's value by `Value::identity`), so renaming or reformatting computes
  nothing again. A handle read without them gives 0, a failed reading NaN.
- `wgsl.rs`: the pixel stage as one WGSL function of the pixel sources and a uniform struct fed
  by the frame-stage nodes it reads (knobs, features and signal reads among them, so turning a
  knob changes no WGSL); a loop is a `for` up to `l<i>_count`, its state `var`s, NaN after it
  when the count is not whole.

```sh
cargo run -p nagelfluh --example emit -- crates/nagelfluh/tests/fixtures/mandelbulb.nf mel_2
```

`emit` serves the module `track` with the features named after the file, `data`, `audio` and
`modules/`, and binds the input `sound` at the track stage; it computes no whole-track value, so
`tests/fixtures/low_kick.nf` compiles without a sound.

```sh
cargo run -p nagelfluh --example emit -- crates/nagelfluh/tests/fixtures/low_kick.nf
```

`tests/evaluate.rs` states that lowering preserves meaning: for generated arithmetic scenes the
residual program on the CPU equals the scene run on values. `tests/wgsl.rs` validates the WGSL
with naga; `tests/scale.rs` compiles a chain of 2000 definitions, a loop unrolled 1024 times and
two nested unrolled loops of 100 steps; `tests/mandelbulb.rs` checks `tests/fixtures/mandelbulb.nf`
against the estimator written in Rust, unrolled and as a loop, and that its radius follows the
smoothed feature. `tests/signal.rs` checks filters on tables, their findings, and staging with
features, filters and knobs against the scene computed in Rust; `tests/knobs.rs` knobs as
uniforms, controls, loop counts and filter parameters; `tests/holes.rs` holes; `tests/tracks.rs` whole-track values (inputs, operators,
chains, readings, wrong types, the memo) and `tests/fixtures/low_kick.nf` against its analysis done with
the audio crate's operators.

## Surface syntax

`parse.rs` and `parse/`: `parse_term`, `parse_file` (`use m;` lines, `name = term;` lines, each
name once, then `provide term`; with a `Host`) and `parse_line` (a definition or a term) give a
`Parsed`: the program, its inputs (each a free variable, the first written outermost, with its
label and the closed program of its type) and the span of every place. The grammar is in `parse/grammar.rs`. Names resolve to
lambda parameters and definitions, else to the `Environment`, a table of names to normal forms;
`core_environment()` holds `Num`, `Text`, the arithmetic builtins and `iterate`. `knob`, `use`
and `_` are syntax. `a + b` is `add a b`, `-a`
is `neg a`, with those names looked up in the environment. `#name` is the named atom on level 0. `evaluate_parsed` runs a
parsed program with its givens supplied as values, types (a check) or unknowns. `print` writes a
value so it parses back where it can, a computed unknown with the operators where it has one and,
when it occurs more than once, as `$1` after the root; `render_errors` and `render_findings` render with ariadne.

`parse::outline(source)` gives the spans an editor works on, from the syntax tree alone: each
`use`, each definition's name, value and whole statement, each argument of an application (a
name or `m.f` applied to arguments one after another), each knob and hole, the `provide`, a
function's parameters and inside. `parse::uses_of(source, name)` gives the top-level definition
`name` and every use it reaches: not a parameter, an inner definition or a later definition of
the name, nor a label or a lookup after a dot. Neither resolves names, so both work on a file
that does not check. On a file that does not parse they see what the grammar recovers: a
definition whose value does not parse is kept with its value skipped to its `;`, a line that is
no definition is skipped to its `;`; an error after `provide` keeps nothing.
`parse_file_recovering` gives the program of such a file, every error and `!` in their places.

## The editor's graph

`editor::editor_graph(source, host)` gives the program as plain data for a node editor: one
node per definition, one per input label (`given p`) and one for the result (`RESULT`), keyed
by name. A node's `ty` is the checked type of its definition, the program up to it run one level
up, printed; a function definition's is an arrow from its inside, `(Num, Num, Num) -> Num`. Its
`kind` comes from that type's atoms (`kind_of`): numbers (with their count), a function, a
record, a whole-track value (a base type), a sum, `!`. Its `style` is what a module states for
that type in `canvas_style`. A number or tuple of numbers can show a value per frame, a value
whose type states the preview `curve` a curve. A value that is one
application has a row per argument, each with its parameter's name, type and control (a
builtin's from the module's declaration, another function's from its
domain, applied to an unknown of it for the next), and its feed: another node, a knob, a
literal, the enclosing function's parameter, an expression as text, or a hole (`Missing`). Any
other value is one node showing its text, with a row per definition, parameter, input and knob
it reads. A function definition carries its inside as an inner graph with its parameters as
boundaries, each inner node typed by its `cod` once the outer parameters are applied to
unknowns. The check's findings are on the nodes whose statements they fall in, with their kind,
severity and span; `errors` are the parser's. A node's `probe` is the source up to its
definition providing it; `compile_probe` compiles it, one program for a number, one per number
of a tuple of numbers, `ProbeError::CannotShow` for anything else; `Probe::read_at` gives the
source reading a whole-track value at a time, stating the input it needs. A node's `depends`
lists the input labels its value, run on unknowns of the givens, reads; `stage_of(node,
sources)` is the latest stage among their sources. An argument `in.p`, `in` a definition whose
value is a `given`, is fed by the node `given p`. A type is shown with each literal atom as its
base type on its level (`shown`): a known value's type reads `Num`, not `2.958@1`; the checked
type is unchanged. The graph exists for a program with findings, with holes, and with errors
the parser recovers from.

The graph is the program as a function: `inputs` are the keys of the input nodes, one per label,
and `outputs` the result; a definition that only reads an input (a label of `open given (..)`,
or `p = in.p`) is no node, and what reads it is fed by the input. An argument that is itself an
application carries it as a nested node (`InputRow::nested`), keyed `<node>/<position>`
(`NESTED`), with its own rows, type, staged form and inputs, recursively; edits address it by
that key and rewrite that argument. A module applied to a record written out has a row per
label, and a record-valued node its `labels` with types and the `outlets` the program reads of
it (`a.mel`). A node's `staged` is its value on unknowns of the inputs, printed with the inputs
by label and cut at `MAX_STAGED`; an inner node's, on unknowns of the function's parameters,
and its `depends` those of the outer nodes and inputs it reads. An application of a sum of
functions has its `alternatives`, each domain and whether it takes the first argument's type.
A row has the findings within its argument. A function provided by a module file has the
parameter names written there (`sdf.sphere`: `pos`, `r`; `Host::source_of`).

## Edits

`edit::apply(source, edit, host)` rewrites the text for one edit through the outline; bytes
outside the edit stay as they were (comments, spacing, order). A refused edit returns why
(`EditError`) and no text: when it does not apply, or when the new text has a syntax error or an
unbound name the old one did not. An edit that leaves new findings of the check is made; the
editor shows them on the node. An edit names a definition by its name, the result by `RESULT`,
an application nested in an argument by the positions on the way (`wave/0/1`), and what is
inside a function with the function's name before (`shape>body/0`, `edit::WITHIN`).
`restructure.rs` holds the edits that only change how a program is written.

| edit | rewrite |
|---|---|
| `SetValue` | the literal, or the number of a knob; a negative literal argument as `(-0.5)` |
| `ToKnob`, `FromKnob` | `0.3` to `(knob 0.3)` and back; in brackets, since a record after a bare knob would be its settings |
| `Connect` | the argument becomes the source's name; a source written after the target moves up to just before it, refused when it reads something written between |
| `Replace` | in a value, every use of one definition becomes the source |
| `Disconnect` | the argument becomes the text given, else the parameter's declared default as a knob, else a hole |
| `Add` | `f_N = callee ..;` after the last definition, a module's member written `m.f` with `use m;` added after the `use` lines or else below the header comment; a declared number with a default a knob at it, a value of a base type the one input or definition of that type if there is exactly one, else a hole. A member of a module with givens is read from the module applied: from the first definition applying it, else from `m_N = m (label: ..);` added for it |
| `Define` | `name_N = value;` for a value as written, with `use m;` for the module it reads |
| `Duplicate` | a copy of a definition of the file under a free name after it |
| `Bypass` | an application gives way to its first argument |
| `Reset` | a number argument becomes the default its module declares; refused without one |
| `NameThis` | an application nested in an argument becomes `f_N = ..;` before the statement it is in (on the same line inside a function) and is read by that name |
| `Inline` | a definition of the file read exactly once is written where it is read, in brackets, and its statement goes |
| `Delete` | the statement; where it was read there is a hole |
| `Rename` | the definition and every use it reaches; refused when the new name is written as a name anywhere, is a core name or a module's |

## Architecture

```text
kernel/   Term, Symbol, Param, Elim/Intro, evaluation, printing, Hint; atoms, tuples, sums,
          the alternatives view and within; programs, closures, application, arrows; unknowns;
          builtins over a Primitive, functions opened as data, computed unknowns, run types;
          iterate and loops; knobs; holes; opaque base types; interning
builtin/  a module's declarations as values: Primitives, opaque types
host      where modules come from, their cache by content
modules/  the arithmetic module and its table, the scene's inputs, a track (features, filters)
parse/    surface syntax to programs, values to text, errors and findings rendered, the outline
editor, edit
          the editor's graph of a program, edits as rewrites of its text
value, residual/, eval, handles, wgsl, scene
          the seam, the residual program, CPU evaluation, whole-track values and their memo,
          WGSL, compile
```

`parse` depends on the kernel, `builtin`, `modules` and `host`; `host` on `parse` (a file's
`use`s load through it, so the two call each other) and `builtin`; `builtin` on the kernel and
`nagelfluh-module`; the kernel depends on nothing else in the workspace. Extension points: a new
`Symbol`; a module, native (`nagelfluh_module::Module`) or a file, given to the `Host`.

`tests/semiring.rs` checks the formers against the set model of the Lean file and the laws [2.1] to [3.9] with `proptest`; `tests/levels.rs` does the same
for `lift`, literals, base types and `::` ([4.1] to [5.12]), `tests/boxes.rs` for boxes, labels
and projection ([4.6], [6.1] to [6.5], [8.1] to [8.13]), `tests/universes.rs` for universes
([7.1] to [7.9], and section 3 with universes in the terms), `tests/fitting.rs` for the fitting part, `tests/functions.rs` for
programs and functions (sections 9 to 13) against the reference interpreter
`tests/support/program.rs`. The model is `tests/support/`. `tests/arithmetic.rs` checks every arithmetic operation against its CPU function, widths and wrong
arguments, and that types, staging and checks keep their properties with builtins in the programs
(the staging cases are `tests/support/staging.rs`). `tests/surface.rs` checks the surface
syntax: values and findings of source texts, printing and parsing back. `tests/single.rs` checks
frame-stage nodes against Rust's `f32` functions; `tests/manifest.rs` that every test and
example file is a target of the manifest (`autotests` and `autoexamples` are off).

## Commands

```sh
cargo test -p nagelfluh
cargo run -p nagelfluh --example repl
./check
```
