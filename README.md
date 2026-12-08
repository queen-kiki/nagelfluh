# nagelfluh

A small language where a value is a set: everything it might be, all at once. A type is a set
too, one level up, and checking a program is running it up there.

<!-- GitHub has no highlighter for nagelfluh; Scala's is the closest fit. -->

```scala
def Fruit :: Type = lift (#banana | #apple | #berry);
def Blendable :: Type = Fruit | #chocolate@1;

def blender :: Blendable* -> Any = (recipe :: Blendable*) => smoothie: recipe;

def main :: Any = blender (#banana, (#berry | #chocolate));
```

```text
smoothie: (#banana, (#berry | #chocolate))
```

`|` is "either", so that is one recipe and two smoothies. A file is the record of its
definitions, each with its type, and `main` is the one `nf run` prints. Now put in something
that is not `Blendable`:

```scala
def main :: Any = blender (#banana, (#chocolate | #reinforced_concrete));
```

```text
Error: (#banana@1, #chocolate@1) | (#banana@1, #reinforced_concrete@1) does not fit Blendable*
```

A type error stops nothing in the meaning: what fits goes through, what does not is dropped, and
the check says what would be dropped and where, before anything runs. If you do want the concrete
blended, buy a second blender. Functions are values, so `|` works on them as well, and each takes
what it can:

```scala
def omni_blender :: (Blendable | #reinforced_concrete@1)* -> Any =
    (recipe :: (Blendable | #reinforced_concrete@1)*) => rubble: recipe;

def main :: Any = (blender | omni_blender) (#banana, (#chocolate | #reinforced_concrete));
```

```text
rubble: (#banana, (#chocolate | #reinforced_concrete)) | smoothie: (#banana, #chocolate)
```

A name is every definition of it in scope, joined by `|`: writing `def blender` a second time,
with the omni blender's type and body, would have done the same as `blender | omni_blender`.

Types can be recursive, and `fold` takes such a value apart from the inside out:

```scala
// A glass with any number of layers in it.
def Layered :: Type = μ L. glass: () | layer: (Blendable, L);
def parfait :: Layered = layer: (#berry, layer: (#chocolate, layer: (#banana, glass: ())));

// An empty glass pours nothing; a layer pours its ingredient, then what was under it.
def pour :: Layered -> Any = (drink :: Layered) =>
    fold ((g :: glass: ()) => () | (l :: layer: Any) => l.layer) drink;

def main :: Any = pour parfait;
```

```text
#berry, #chocolate, #banana
```

[examples/hello_world.nf](examples/hello_world.nf) is the long version.

None of the above is hand-waved. What a program means is defined and proved in Lean
([model/Core](model/Core)), and [model/SPEC.md](model/SPEC.md) is the same thing in prose.
Four of the theorems: every run ends with one result; if the check finds nothing, the run
drops nothing; a result that is nothing has a reason that can be named; and a run that drops
nothing gives exactly what the program means (shown for programs whose functions take data).
The Rust core follows the model except for a few rules about functions, where it is ahead of
it; [its README](core/README.md) and the SPEC's "Ahead of the Lean core" list them.

## Install

You need Rust. From a clone:

```sh
cargo install --path .
```

That puts two programs in `~/.cargo/bin`: `nf` and `nf-lsp`, the language server.

| | |
|---|---|
| `nf run file.nf`, `nf file.nf` | checks the file, then runs it and prints its `main`; a file that does not check is not run |
| `nf check file.nf` | checks the file and prints its givens and its definitions, each with its type |
| `nf fmt a.nf b.nf` | formats files in place |
| `nf` | a prompt |
| `nf -i file.nf` | a prompt inside the file: its definitions are in scope |

The prompt is a file being written: what it loads and every item typed after it (`def`,
`given`, `mod`, `use`) are one file, and a term typed is read at its end, answered with its
value and type. An item means what it would in the file: a second `def` of a name joins the
first, with the warning a file gets, and a line reads the definitions above it. With
`fruit.nf` holding

```scala
def Fruit :: Type = lift (#apple | #pear);
def favourite :: Fruit = #apple;
def pair :: Any = (favourite, favourite);
```

a session goes:

```text
› (pair, #basket)
#apple, #apple, #basket :: #apple@1, #apple@1, #basket@1
› def crate :: Any = (pair, #crate);
crate = #apple, #apple, #crate :: #apple@1, #apple@1, #crate@1
› def favourite :: Fruit = #pear;
favourite = #apple | #pear :: Fruit
Warning: multiple definitions of constant
```

`:rm name` takes back the lines typed that define a name. When the file, or a module it uses, is
saved, the prompt reads it again and checks the lines again. A line that no longer checks is
stale: left out, and back as soon as it checks. A save that does not check leaves the last version
that did, and the line under the input says so; `:errors` shows why. `:show` prints the session
as the file it is and `:save file` writes it; `:check` and `:run` print what `nf check` and
`nf run` print of it. Types, and the parts of values, are written with the names in scope where
they are (`Fruit -> Fruit`); `:t! term` spells a type out. Ctrl-C stops what runs, Tab completes,
`:help` lists the commands. History is kept in the user's state directory.

## Neovim

This is the nice way to write nagelfluh: the value of whatever you are looking at is shown in
the buffer as you type. Neovim 0.11 or newer, `nf-lsp` on your `PATH`, and in `init.lua`:

```lua
vim.opt.runtimepath:append("~/src/nagelfluh/editors/nvim") -- where you cloned it
vim.lsp.enable("nagelfluh")
```

Open a `.nf` file. What its `main` is appears below its definition, and in normal mode the value
of the expression under the cursor appears below that expression:

```text
def blender :: Blendable* -> Any = (recipe :: Blendable*) => smoothie: recipe;

def main :: Any = blender (#banana, (#berry | #chocolate));
= smoothie: (#banana, (#berry | #chocolate))
```

The last line is not in the file. Besides that you get the usual: drops as diagnostics, warnings,
hover, go to definition (every definition of a name), completion (module members too), symbols
and formatting. To format when you
save:

```lua
vim.api.nvim_create_autocmd("BufWritePre", {
  pattern = "*.nf",
  callback = function()
    vim.lsp.buf.format({ name = "nagelfluh" })
  end,
})
```

If nothing happens:

- `:set filetype?` should say `nagelfluh`. If it says nothing, the `runtimepath` line points at
  the wrong place.
- `:checkhealth vim.lsp` says whether `nf-lsp` was found and attached.
- There are no colours until the server attaches. Highlighting is the server's semantic tokens;
  there is no syntax file.

Another editor needs only an LSP client that starts `nf-lsp` on standard input and output. The
two values in the buffer are this server's own messages, `nagelfluh/provided` and
`nagelfluh/preview`; [editors/nvim/plugin/nagelfluh.lua](editors/nvim/plugin/nagelfluh.lua) is
eighty lines and shows what to do with them.

## The language on one page

| you write | it is |
|---|---|
| `#tea`, `#42` | a name; any word or number after `#` |
| `()`, `!` | the empty tuple; nothing at all |
| `a \| b`, `a & b` | either; what both are |
| `a, b` | each of `a` followed by each of `b`. Tuples are flat: `(#a, #b), #c` is `#a, #b, #c` |
| `{a}`, `l: a` | a box, which is how a tuple gets inside a tuple; a box with a label |
| `unbox a`, `a.l`, `a.0` | what a box holds; what the boxes labelled `l` hold; the first atom |
| `lift a`, `lower a` | `a` one level up, where it is a type; one level down |
| `key` | the key of the function it is written in, or of the file: `key.seal a` puts `a` in a box no name can make or read, `key.open b` reads such boxes |
| `#tea@1` | `lift #tea`, written short |
| `Atom`, `Atom@n` | any atom, any on level `n`: the types that are already there |
| `Any` | any data, `Atom*`, from the prelude |
| `Univ@n`, `Type` | the type of the values on level `n`; `Type` is `Univ@1`, from the prelude |
| `T*` | any number of `T` in a row |
| `μ T. d` | a recursive type; `mu` if your keyboard has no `μ` |
| `e :: T` | the part of `e` that fits `T`. The rest is dropped and reported |
| `(x :: T) => e`, `x => e` | a function |
| `A -> B` | the type of a function |
| `f a` | application. A tuple applied gives each part the argument: `(f, g) x` is `(f x, g x)`; data and boxes give themselves |
| `fold f a` | every box in `a`, innermost first, replaced by what `f` makes of it |
| `let x = e; body` | a definition inside a term |
| `def x :: T = e;` | a definition of a file, with its type: `e` is tested against it and then restricted to it, so `def f :: Fruit -> Any` takes fruit only; `private def` keeps it out of the file's record |
| `native def x :: T;` | a definition the host makes: the member `x` of the native module named like the file. The check goes by `T` |
| `given x :: T;` | the rest of the file is a function of `x` |
| `mod m;`, `native mod m;` | the file `m` beside this one, or of the standard library; its native side |
| `use a.b;`, `use e.*;` | `b` in scope as `a.b`; every label of the record `e` in scope |
| `#![no_std]` | this file has no prelude |

Loosest to tightest: `::`, `|`, `&`, `,`, `l:`, `->`, application, `.l` and `T*`; `lift`,
`lower`, `unbox` and `fold` apply as functions do. A function reaches as far as the codomain
of `->`, so `(x :: A) => b | (y :: B) => c` is a sum of two functions and `x => (a, b)` needs
its brackets. A name is
every definition of it in scope, joined by `|`; nothing hides another, and definitions that
overlap, repeat or join a constant are warned about. Unless it says `#![no_std]`, a file starts
with `private mod std; use std.prelude.*;`. The whole grammar with every rule behind it is in
[model/SPEC.md](model/SPEC.md).

Things that surprise people:

- `&` only asks. It never reports anything. `::` and a function's parameter drop what does not
  fit, and each drop is reported.
- `!` is failure. A term that is nothing, or that a check cannot show to be something, is
  reported as "may be nothing" where it is written.
- A function whose parameter has a type is checked where it is written, on something of that
  type. `x => e` takes anything, so it is checked where it is applied, with what it is applied
  to.
- `x => e` takes data. A function that takes a function has to say so:
  `(f :: Fruit -> Fruit) => f (f #apple)`.
- A function type is a promise, kept where the function is given and not where it is later
  called. A function fits `A -> B` only if it takes all of `A` and gives a `B` for it: a
  function on apples only is not a `Fruit -> Fruit`, neither is `(x :: Fruit) => #rock`, and
  `Any -> Any` is not "any function". `f :: A -> B` tests `f` and leaves it as it is. A helper that works for
  any type takes the type: `(S :: Any) => (f :: S -> S) => (z :: S) => f (f z)`.
- The type of a result may depend on the argument: `(x :: Fruit) -> x` is the type of the
  functions that give back what they are given; that is settled at each call.
- In a check an input is something of its type. A result shown as `T` is something for every
  input; one shown as `T | !` comes with a "may be nothing".
- In a check, alternatives of functions given an input that each may take give the union of
  their results: with `let h = ((x :: Fruit) => #f) | ((x :: Nut) => #n);`, the type of
  `(y :: (Fruit | Nut)) => h y` is `(Fruit | Nut) -> (#f@1 | #n@1)`.
- A function takes one value. A tuple of functions gives each the whole value. A record with
  a part that is `!` is `!`.
- There are no numbers and no texts: a leaf is a name. Counting is done with chains of boxes,
  `NatTree`, which `fold` walks. The module `tiny_std` has some, made by the host and spelled
  with names: `int_add (int #40) (int #2)`, `float #1.5`, `text #hello`.
- A file with givens is a record that ends in a function: `given x :: T;` makes the rest of the
  file a function of `x`, and applying the file to a value gives the record of the rest. The
  definitions before a given are in scope in its type.
- A key belongs to the function written around it, by what that function is: the same function
  gives the same key on every call, and so does one written alike elsewhere. A module that keeps
  its `key.seal` to itself and provides `key.open`, a type made with `key.seal` and functions
  making values of it, has values nobody else can make: `key.seal T` is the type of what
  `key.seal` makes of a `T`.

## Working on it

```sh
cargo test                                      # everything
cargo test -p nagelfluh-core                    # the core alone
cargo run --bin nf -- run examples/hello_world.nf   # nf without installing it
cargo run --bin nf -- run --check-native file.nf    # natives checked against their native defs
cd model && lake build                          # the Lean proofs
```

```text
model/         the Lean core and SPEC.md, written from it
core/          the core in Rust, nagelfluh-core: data, values, programs, running, checking
src/parse/     text to programs and back; the formatter
src/modules/   counting, and tiny_std's native side
src/native/    a module written in Rust: its members, its functions on data, its key
src/host.rs    where a `mod` finds its module, and the cache
src/editor/    a checked file as the language server wants it
src/language/  the language server
src/session/   a host, a loaded file and the items typed after it, as one file; what changes
src/watch.rs   which of some files changed on disk
src/repl/      the prompt in a terminal, on a session
src/bin/       nf, nf-lsp
modules/       the standard library, in nagelfluh: std.nf, prelude.nf, tiny_std.nf
editors/nvim/  the Neovim side
tests/         one target per file
```

The core depends on nothing else here and has [its own README](core/README.md). `modules` and
`native` know the core's values. `parse` and `host` call each other, because a file's `mod`
loads through the host and the host parses what it serves. `editor` sits on those two,
`language` on `editor`. `session` holds a host and computes; `watch` knows nothing of
nagelfluh; `repl` puts a session, a watch and the language server's document together.

There are two ways to add to the language without touching the core: a module as a `.nf` file,
and a native module, written in Rust, both handed to a `Host`. A native module's functions are
written for one tuple per argument, each argument read from its tuple (`FromData`) and the
result made data (`IntoData`):

```rust
NativeModule::new("tiny_std").function("int_add", |a: Int, b: Int| Int(a.0.wrapping_add(b.0)))
```

The file of the same name declares each function with its type, which is what the check goes
by and what the function is held to:

```scala
native def int_add :: Int -> Int -> Int;
```

Applied to alternatives, the function is applied to each and the results are joined; applied to
more than it can list, such as a type, it gives the declared result type. A function no file
declares, and a declaration no function answers, are errors when the module loads.
`nf run --check-native` fails where a function gives something outside its declared result
type, or nothing, for an argument its type takes. `src/modules/tiny_std.rs` is the example.
A function reads a `Name`, a `Tuple` as it is (a type given as an argument too), or a type of
its module's own. Where one tuple at a time is too coarse, such as a function given a type that
should give more than its declared result type, a module offers an `Operation` on whole sets
instead, `.operation("view", 2, op)`, declared the same way and given the bound first.

Every source file opens with what it is for and what it must not know, so start there. The
house style is [.claude/rules/style-rust.md](.claude/rules/style-rust.md).
