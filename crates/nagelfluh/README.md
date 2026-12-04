# nagelfluh

A small dependently typed lambda calculus in the Martin-Löf tradition, used as the scene language
of viz. A scene is one term in a `.nf` file. It is checked to be a `Num 1` (a distance), evaluated
strictly to a value that is stuck on the givens (`p`, `t`, the features of the track), and that
value is lowered to a program: a signed distance function of the position `p`, emitted as WGSL,
with parameters computed per frame from `t` and the features.

## The calculus

Every rule of a type former sits in that former's file under `src/kernel/` (or in the symbol's
own file for `iterate`), as a table at its top.

| type former | formation | introduction | elimination | computation |
|---|---|---|---|---|
| universes (`universe.rs`) | `Type : Kind`; `Kind` has no type | | | |
| Π (`function.rs`) | `A : s1`, `x : A ⊢ B : s2` ⊢ `(x : A) -> B : s3` for `(s1, s2, s3)` in `(Type, Type, Type)`, `(Type, Kind, Kind)`, `(Kind, Kind, Kind)` | `x : A ⊢ b : B` ⊢ `x => b : (x : A) -> B` (checked), `(x : A) => b` (inferred) | `f a`, `a : A` ⊢ `B[a]` | a closure entered with `x = a` |
| `Nat` (`nat.rs`) | `Nat : Type` | `0, 1, ..` | `iterate n f z : A` for `f : A -> A`, `z : A` | `iterate 0 f z = z`, `iterate (k+1) f z = iterate k f (f z)` |
| `Num` (`tuple.rs`) | `Num n : Type` for `n : Nat` | `1.5 : Num 1`; `(a, b) : Num (m + n)` for `a : Num m`, `b : Num n`, flattened | `v.i : Num 1` for a literal `i` below the width | `(a0, .., ak).i = ai` |
| boxes and records (`record.rs`) | `{A}`, `l: A`, and a tuple of types, are types | `{e} : {A}`, `l: e : l: A`; a tuple's type is the tuple of its atoms' types | `t.l` the contents of the box labelled `l`; `t.i` the atom at position i (a box stays a box); `unbox b` | `(.., l: e, ..).l = e`, `unbox {e} = e` |
| `Bool` (`boolean.rs`) | `Bool : Type` | `true`, `false` | `if c a b : A` | `if true a b = a`, `if false a b = b` |
| `Text` (`atom.rs`) | `Text : Type` | `"..."` | | |
| a module's base type (`module_types.rs`) | `Sound`, `Curve`, .. : `Type`, declared by a module (`viz-data` declares the track types) | the module's constants and givens | the module's constants | the module's realisations |

- A tuple is a flat sequence of atoms. `{e}` is one atom flattening does not look into; `l: e`
  is a box with a name, part of its type. A tuple of labelled boxes is a record, written as a
  type the same way: `(z: Num 3, dr: Num 1)`. Order is part of the type. Bare atoms may stand
  beside labelled boxes; a box may hold a function. A label twice in one tuple would make a sum
  (`(x: a, x: b)` has under `x` a sum of `a` and `b`); sums are not built yet, and the checker
  says so.
- There is no `(Kind, Type)` rule: a value cannot take a type as argument, so there is no
  polymorphism over types and no `Type : Type`.
- A `Nat` counts as a `Num 1` in a tuple and as an argument of a builtin; `+` and `*` of `Nat`s
  stay `Nat`. `count x` is the `Nat` below a `Num 1`.
- Builtins and `iterate` have no type alone: written with all their arguments, their typing rule
  computes the result type from the arguments' types (`AppliedTyping`), so `+`, `length` and
  `mix` work at every width without implicit arguments.
- A λ applied directly, `(x => b) a`, is a definition: `a`'s type is inferred and `b` checked
  with `x` bound to `a`'s value.

### Evaluation

Strict, by environments: normalisation by evaluation (`kernel/eval.rs`). `evaluate` takes a term
and an environment of values to a value: a number, a tuple of values, a closure, or a neutral
(stuck on a given). An argument is evaluated once before it is bound; a value is remembered by
address for the session and never evaluated again. `read_back` turns a value into a term, under
binders too, for printing and for comparing types. Only checked terms are evaluated, and every
checked term terminates, so there is no step budget. What can still make an edit slow is a large
literal `iterate` count, bounded by `MAX_UNROLL` (1024): above it the count stays a loop.

A term prints with its sharing: a subterm reached twice prints once, as `$1`, after the root
(`mul($1, $1) where $1 = mul(t, t)`); printing is cut at `MAX_PRINTED` characters.

## Surface

```text
term    := (name (":" term)? "=" term ";")* tuple   definitions, each seen by the next
tuple   := element ("," element)*                   tuple if there is at least one comma
element := label ":" arrow | arrow                  a labelled box, or an atom
arrow   := sum ("->" arrow)?                        function type, right associative
sum     := product (("+" | "-") product)*
product := unary (("*" | "/") unary)*
unary   := "-" unary | app
app     := proj proj*                               application, left associative
proj    := primary ("." index)*                     projection, binds tighter than application
index   := nat | label | "(" term ")"
primary := float | nat | string | "{" term "}"
         | name "=>" term                           λ, checked against a known function type
         | "(" name ":" term ")" "=>" term          λ with its parameter's type
         | "(" name ":" term ")" "->" term          dependent function type
         | name | "(" ")" | "(" term ")"
```

- `x = v; body` is `(x => body) v`; `x : T = v; body` is `(x => body) (v : T)`. A definition
  may stand wherever a term does. A file is a list of definitions followed by the result.
- A λ needs its parameter's type where nothing gives it: bind it with a stated type
  (`f : Num 3 -> Num 1 = x => ..;`) or write the parameter's type (`(x : Num 3) => ..`).
- `.name` after a term is a label projection; a computed position is written `.(i)`.
- `(x : A) => b` and `(x : A) -> B` bind `x`; `(x: A, y: B)` (two or more fields) is a record.
  A one-field record type in a function's domain cannot be written as `(x: A) -> B`, which is a
  binder.
- `a + b` is the builtin `add a b`, whatever `add` is bound to; `-a` is `neg a`.
- `1.5` is a `Num 1`, `2` a `Nat`. After a dot, `0.1` is two indices: `t.0.1`.
- `//` starts a comment.
- Free names: the core's (`Type`, `Nat`, `Num`, `Bool`, `Text`, `true`, `false`, `if`, `unbox`,
  `iterate`), the features of the track (`Num 1 -> Num 1`), and every declaration of the loaded
  modules (`p : Num 3`, `t : Num 1`, the builtins, the filters, a host's types and constants).

## Writing a scene

A scene is a `.nf` file: definitions, then a term whose value is a distance (one number) at the
position `p`. Features of the track are functions of time, read at `t`; in viz they are named as
in `crates/app/README.md` (`rms t`, `mel_2 t`, `onset_strength t`). Feature values are raw (mel
bands in dB, onset strength up to about 10), so map them to 0..1 with `clamp`. Filters make them
move smoothly: `smooth seconds feature t`, `envelope attack release feature t`.

```text
kick = clamp (envelope 0.01 0.35 onset_strength t / 6.0) 0.0 1.0;
box : Num 3 -> Num 1 = size => q = abs p - size; length (max q 0.0) + min (max q.0 (max q.1 q.2)) 0.0;
box ((0.35, 0.35, 0.35) * (1.0 + 0.4 * kick))
```

`scenes/mandelbulb.nf` (power on smoothed `mel_2`) and `scenes/kick_box.nf` (onsets kick a carved
box and its satellites) are examples. In the window, `--graph` reloads the file on save.

## Knobs

`knob 0.3` boxes a literal: it never folds, its value is supplied per frame (the boxed literal
unless the host overrides it), and it reaches the shader as a uniform, so turning it changes no
WGSL. `knob 3` is a `Nat`. Optional overrides follow in parentheses: `knob 0.3 (min: 0.1, max:
0.6, step: 0.01, unit: "s", label: "size")`; otherwise the control is the one of the parameter the
knob is plugged into. In an `iterate` count a knob makes a loop counted per frame. As an
operator's or a filter's parameter it is read at its boxed value; a change rewrites the literal
and re-tabulates what depends on it. `Residual::knobs` lists them (place, value, control),
`Residual::frame_with_knobs` evaluates with values set.

## The editor's graph

`scene::editor_graph(source, environment)` gives the program as plain data for the node editor
(`editor.rs`): one node per definition and the result, keyed by name. A value that is one
application of a declared constant (an operator, a reader, a filter, a host's function) has the
constant's parameters as rows, each with its type, its control, and its feed: another node, a
knob (the inline control), a plain literal, a function's parameter, or a larger expression as
text. A value is one node with its text unless it is one application of a declared constant
other than `+ - * /` or of a function definition; then it has rows, and each argument that is a definition's name is a
wire (an applied function definition also has a wire from the definition). Records print as
records (`(z: 1.0, dr: 2.0)`). Rows of an application carry the position of their argument. A function definition carries its inside as an inner graph with its
parameters as boundaries. Per node: the type, the kind for colouring (field, number, signal,
track, record, function, from the colour role a module declares for a base type), what it can show live (a value per frame, a whole-track curve,
nothing), and a probe: the program up to the definition, returning it, which
`scene::lower_probe` lowers so a host can show the value.

## Edits

`edit::apply(source, edit, environment)` rewrites the text for one edit and checks the result;
bytes outside the edit stay as they were (comments, spacing, order). A refused edit returns why
(`EditError`) and no text. `parse::outline` gives the spans it works on: each definition's name,
value and statement, and each argument of a call.

| edit | rewrite |
|---|---|
| `SetValue` | the literal, or the literal of a knob |
| `ToKnob`, `FromKnob` | `0.3` to `knob 0.3` and back |
| `Connect` | the argument becomes the source's name, whatever was there; a source written after the target moves up to just before it, refused when it reads something written between |
| `Replace` | in an expression, every use of one definition becomes the source |
| `Disconnect` | the argument becomes the text given, else the parameter's default as a knob, else a hole |
| `Add` | `callee_N = callee ..;` after the last definition: a parameter with a default a knob at it, an input of a base type the one given or definition of that type if there is exactly one, else a hole |
| `Delete` | the statement; where it was read there is a hole |
| `Rename` | the definition and every use it reaches (`parse::uses_of`): not a parameter, an inner definition or a label of the same name; refused when the new name is used |

## Holes

`_` is an input not connected yet. It checks against any type, and the checker keeps the type
expected of it (`Checker::holes`); in arithmetic it takes the type of the first argument that is
not a hole, or the narrowest number the operator accepts. A program with holes is checked and has
an editor graph (a hole is a row fed `Missing`), but it is not lowered: compiling it gives
`CompileError::Open`, "2 inputs not connected", with each hole's place.

## Program of a scene

- The stage of a node follows from what it depends on: `p` is the pixel stage (WGSL), `t` and
  features the frame stage (CPU, once per frame, entering the shader as uniforms), the signal time
  of a filter the track stage (once per edit), nothing the constant stage (folded).
- `iterate n f z` with a count that is not a literal (`count (8.0 + 0.0 * t)`) stays a neutral
  holding `f` and becomes a WGSL `for` loop with a named bound.
- `smooth seconds signal time` and `envelope attack release signal time` read a filtered signal
  (`signal : Num 1 -> Num 1`). It is tabulated over the track at `TABLE_RATE` (240 Hz) once per
  edit, filtered, and read per frame with linear interpolation.
- Widths come from the types; lowering still infers them on the residual program and checks them
  there, as a second guard.

## Architecture

```text
kernel/       Term, Symbol (rule, typing, span), Intro/Elim, the type formers, Checker, the
              strict evaluator and read-back, sharing-aware printing, Hint
builtin/      Prim over any module's constant: fold, distribute, apply, its typing through the bridge
module_types  between module types (glue crate, data) and kernel types; NamedType for base types
modules/      this crate's own modules: scene (p, t), arithmetic and vectors (arithmetic_table.rs),
              filters (smooth, envelope)
given.rs      Given: a declared given's component (per pixel or per frame), signal time, loop state
iterate.rs    Iterate: unrolling, its typing
signal/       Filtered (a module constant with a track realisation, read at a time), Sample
environment   free names to closed terms: the core, then the loaded modules' declarations
parse.rs      logos, chumsky, resolution of names, ariadne
value.rs      the seam: a value as a number, tuple, closure or neutral, with its span
residual/     Residual, Program, Node, Op, Stage: plain data; lower.rs builds it from a value
eval.rs       CPU evaluation of any stage of the residual; tabulation of signals
wgsl.rs       the pixel stage as one WGSL function and a uniform struct
scene.rs      compile(source, Track): parse, check, evaluate, lower; Residual::tabulate, ::frame
```

Dependencies point down the list: the kernel knows nothing of the rest, the symbols know the
kernel, `value` knows the symbols, `residual` knows values only (through `value.rs`), `eval` and
`wgsl` know `residual`. No GPU, no UI, no other
crate of the workspace.

Extension point: a module (`Environment::with_modules`). Everything a program names beyond the
core of the calculus (its types, `iterate`, `if`, `unbox`) and the track's features is a module's
declaration: the givens `p` and `t` (module `scene`), arithmetic and vectors (`arithmetic`), the
filters (`filters`). A host loads more: `viz-data` declares the track types and their readers.
A constant with declared types (no computed rule) is a curried function of those types and applies
partly; a computed rule types only full applications. A whole-track value (a given of a base
type, a track realisation applied to numbers and whole-track values) is a handle in the residual
program, computed once per edit through a memo the host keeps (`Residual::tabulate_with`), and
read per frame by a constant's frame realisation.

### The value seam

What lowering, the CPU evaluator of the residual and WGSL emission see of evaluation
(`value.rs`): a `Value` with `view()` (`Number`, `Tuple`, `Closure`, `Neutral`), `apply`, `id`
(shared values have one), `span`, and the neutrals `Given`, `Builtin`, `Project`, `Iterate`,
`Sample`, `Filtered`. A different kernel provides the same.

### Using a compiled scene

`compile` gives a `Residual`. `Residual::tabulate(track, features)` once per edit gives the
tables; `Residual::frame(t, features, tables)` per frame gives the value of every frame-stage
node; `emit(residual, function, struct)` gives the WGSL text and the uniforms (name, width, node,
byte offset); `Shader::pack(frame values)` fills the uniform buffer. Features are a callback
`(name, seconds) -> value`.

The emitted function is `fn <function>(p: vec3<f32>, u: <struct>) -> f32`, preceded by the
declaration of the struct.

## Adding a builtin

A builtin is a constant of a module (`crates/nagelfluh-module`, README there). A host offers its
own module: `Environment::with_modules(vec![module], &features)`, as `tests/modules.rs` does; its
names are in scope beside the standard modules', and a name declared twice is a load error. This
crate's arithmetic is such a module: to add to it, add one entry to `TABLE` in
`src/modules/arithmetic_table.rs`:

```rust
Entry { name: "twice", kind: Kind::Map1(|x| 2.0 * x), nat: false, wgsl: "(2.0 * {0})" },
```

`kind` fixes arity, computation and the typing rule (`Map1`..`Map3` component-wise, `Num n` to
`Num n` with `Num 1` arguments repeated, `Reduce1` and `Reduce2` vectors to a `Num 1`, `Vector1`
`Num n` to `Num n`, `ToNat` a `Num 1` to a `Nat`); `nat` keeps `Nat` arguments `Nat`.

## Adding a type former

A symbol per formation and per introduction, each implementing `Symbol` with `infer` (and `check`
where it is checked against a known type); its elimination an `Intro` impl whose `beta` is the
computation rule and whose `infer_elim` its typing, so `Elim<YourIntro>` is the eliminator.
Put the rules' table at the top of the file and the type's name in `environment.rs`.

## Tests

`tests/reduce.rs` is the kernel's test file as forked. Its `check` type-checks first; a term that
no longer checks expects the checker's message.

## Commands

```sh
cargo test -p nagelfluh
cargo run -p nagelfluh --example repl
cargo run --release -p nagelfluh --example emit -- crates/nagelfluh/scenes/pulse.nf bass
./check
```

The `emit` example prints the WGSL to stdout, and the node counts per stage, the length of the
WGSL and the time of each step to stderr.
