# nagelfluh

A small lambda calculus with de Bruijn indices, open symbols and normal-order reduction, used as
the scene language of viz. A scene is one term in a `.nf` file. Its normal form is a program: a
signed distance function of the position `p`, emitted as WGSL, with parameters computed per
frame from the time `t` and the features of the track.

## Surface

```text
term    := (name "=" term ";")* tuple   definitions, each seen by the ones after it
tuple   := sum ("," sum)*                tuple if there is at least one comma
sum     := product (("+" | "-") product)*
product := unary (("*" | "/") unary)*
unary   := "-" unary | app
app     := proj proj*                    application, left associative
proj    := primary ("." index)*          projection, binds tighter than application
index   := nat | name | "(" term ")"
primary := float | nat | string | name "=>" term | name | "(" ")" | "(" term ")"
```

- `x = v; body` is `(x => body) v`. A definition may stand wherever a term does, in a λ body
  too. A file is a list of definitions followed by the result.
- `a + b` is the builtin `add a b`, whatever `add` is bound to; `-a` is `neg a`.
- `1.5` is a float and `2` an integer; builtins take both. After a dot, `0.1` is two indices:
  `t.0.1`.
- `//` starts a comment.
- Free names are, in order: `p` (the tuple `(p.x, p.y, p.z)`), `t`, `iterate`, the features of
  the track (functions of time: `bass t`), the filters, the builtins.

```text
radius = 1.0 + 0.2 * smooth 0.1 bass t;
length p - radius
```

## Writing a scene

A scene is a `.nf` file: definitions, then a term whose value is a distance (one number) at the
position `p`. Features of the track are functions of time, read at `t`; in viz they are named as
in `crates/app/README.md` (`rms t`, `mel_2 t`, `onset_strength t`). Feature values are raw (mel
bands in dB, onset strength up to about 10), so map them to 0..1 with `clamp`. Filters make them
move smoothly: `smooth seconds feature t`, `envelope attack release feature t`.

```text
kick = clamp (envelope 0.01 0.35 onset_strength t / 6.0) 0.0 1.0;
box = size => q = abs p - size; length (max q 0.0) + min (max q.0 (max q.1 q.2)) 0.0;
box ((0.35, 0.35, 0.35) * (1.0 + 0.4 * kick))
```

`scenes/mandelbulb.nf` (power on smoothed `mel_2`) and `scenes/kick_box.nf` (onsets kick a carved
box and its satellites) are examples. In the window, `--graph` reloads the file on save.

## Model

- Position, time and features are givens: symbols with no rule. A builtin is a symbol whose rule
  folds when its arguments are numbers, distributes over tuple arguments when it acts component
  by component, and is stuck otherwise. Reduction leaves a first-order DAG of stuck builtins
  over givens.
- Vectors are tuples of floats. A tuple flattens, so `(p, 1.0)` has four components. Types
  (`f32` to `vec4<f32>`) are inferred on the residual DAG, not in the kernel.
- The stage of a node follows from what it depends on: `p` is the pixel stage (WGSL), `t` and
  features the frame stage (CPU, once per frame, entering the shader as uniforms), the signal time
  of a filter the track stage (once per edit), nothing the constant stage (folded).
- `iterate n f z` unrolls when `n` is a whole number up to `MAX_UNROLL` (2, for reduction time, see
  "Sharing"); otherwise it stays
  stuck, holding `f`, and becomes a WGSL `for` loop with a named bound.
- `smooth seconds signal time` and `envelope attack release signal time` read a filtered signal.
  The signal, a function of time, is tabulated over the track at `TABLE_RATE` (240 Hz) once per
  edit, filtered, and read per frame with linear interpolation.
- A λ, a builtin, a given and a filter carry a hint: the name and source span they were written
  with. Equality ignores it. Errors of lowering point at the span of the nearest written node.

## Architecture

```text
kernel/       Term, Symbol, rule, Intro/Elim, λ, tuples, numbers, Hint
builtin/      Prim over the registry Builtins (table.rs); fold, distribute, apply, typing, WGSL
given.rs      Given: p.x, p.y, p.z, t, signal time, loop state
iterate.rs    Iterate: unrolling
signal/       Filter (open set: smooth.rs, envelope.rs), Filtered, Sample
environment   free names to closed terms
parse.rs      logos, chumsky, resolution of names, ariadne
residual/     Residual, Program, Node, Op, Stage: plain data; lower.rs builds it, LowerError
eval.rs       CPU evaluation of any stage; tabulation of signals
wgsl.rs       the pixel stage as one WGSL function and a uniform struct
scene.rs      compile(source, Track), Residual::tabulate, ::frame, ::distance
```

Dependencies point down the list: the kernel knows nothing of the rest, the symbols know the
kernel, `residual` knows the symbols, `eval` and `wgsl` know `residual`. No GPU, no UI, no other
crate of the workspace.

Extension points: `Builtins::with` (a builtin), `Filters::with` (a filter), both open registries
consulted by `Environment`.

### Sharing

Substitution copies terms and `Term::reduce` has no memory, so a value used `k` times per step of
an unrolled loop is reduced `k^n` times after `n` steps. `iterate 12 (x => x * x + x) t` has 27
nodes as a DAG; `Term::reduce` takes 5.0 s and prints a normal form of 4.25 million characters.
Lowering reduces with a walk memoised by term address and hash-conses nodes by structure, so the
residual DAG is small, but the kernel's `whnf`, called inside rules, is not memoised.
An unrolled mandelbulb step lowers in about 0.1 s, two in about 60 s, so `MAX_UNROLL` is 2 and
`scenes/mandelbulb.nf`'s count of 8 lowers to a loop, in 5 ms.

### Program of a scene

`compile` gives a `Residual`. `Residual::tabulate(track, features)` once per edit gives the
tables; `Residual::frame(t, features, tables)` per frame gives the value of every frame-stage
node; `emit(residual, function, struct)` gives the WGSL text and the uniforms (name, width, node,
byte offset); `Shader::pack(frame values)` fills the uniform buffer. Features are a callback
`(name, seconds) -> value`.

The emitted function is `fn <function>(p: vec3<f32>, u: <struct>) -> f32`, preceded by the
declaration of the struct.

## Adding a builtin

Add one entry to `STANDARD` in `src/builtin/table.rs`:

```rust
Builtin { name: "twice", kind: Kind::Map1(|x| 2.0 * x), wgsl: "(2.0 * {0})" },
```

`kind` fixes arity, folding, CPU evaluation and typing (`Map1`..`Map3` component-wise, `Reduce1`
and `Reduce2` vectors to a scalar, `Vector1` vector to vector). `wgsl` is a template; `{0}`, `{1}`
and `{2}` are the arguments. A caller may add one without editing the table:
`Environment::new(..).builtins.with(&TWICE)`, as in `tests/signal.rs`.

## Tests

`tests/reduce.rs` is the kernel's test file as forked, unregistered: it calls `parse` as returning
`Result<Term, _>`, and `parse` returns `Result<Option<Term>, _>`.

## Commands

```sh
cargo test -p nagelfluh
cargo run -p nagelfluh --example repl
cargo run --release -p nagelfluh --example emit -- crates/nagelfluh/scenes/pulse.nf bass
./check
```

The `emit` example prints the WGSL to stdout, and the node counts per stage, the length of the
WGSL and the time of each step to stderr.
