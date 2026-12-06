# nagelfluh

A small language where a value is a set: everything it might be, all at once. A type is a set
too, one level up, and checking a program is running it up there.

<!-- GitHub has no highlighter for nagelfluh; Scala's is the closest fit. -->

```scala
Fruit = lift (#banana | #apple | #berry);
Blendable = Fruit | #chocolate@1;

blender = (recipe :: Blendable*) => smoothie: recipe;

provide blender (#banana, (#berry | #chocolate))
```

```text
smoothie: (#banana, (#berry | #chocolate))
```

`|` is "either", so that is one recipe and two smoothies. Now put in something that is not
`Blendable`:

```scala
provide blender (#banana, (#chocolate | #reinforced_concrete))
```

```text
smoothie: (#banana, #chocolate)
Error: argument dropped: #banana, (#chocolate | #reinforced_concrete) does not fit (#apple@1 | #banana@1 | #berry@1 | #chocolate@1)*
```

A type error stops nothing. What fits goes through, what does not is dropped, and you are told
what was dropped and where. If you do want the concrete blended, buy a second blender.
Functions are values, so `|` works on them as well, and each takes what it can:

```scala
omni_blender = (recipe :: (Blendable | #reinforced_concrete@1)*) => rubble: recipe;

provide (blender | omni_blender) (#banana, (#chocolate | #reinforced_concrete))
```

```text
rubble: (#banana, (#chocolate | #reinforced_concrete)) | smoothie: (#banana, #chocolate)
```

Types can be recursive, and `fold` takes such a value apart from the inside out:

```scala
// A glass with any number of layers in it.
Layered = μ L. glass: () | layer: (Blendable, L);
parfait = layer: (#berry, layer: (#chocolate, layer: (#banana, glass: ())));

// An empty glass pours nothing; a layer pours its ingredient, then what was under it.
pour = (drink :: Layered) =>
    fold (((g :: (glass: ())) => ()) | ((l :: (layer: Any)) => l.layer)) drink;

provide pour parfait
```

```text
#berry, #chocolate, #banana
```

[examples/hello_world.nf](examples/hello_world.nf) is the long version.

None of the above is hand-waved. What a program means is defined and proved in Lean
([model/Core](model/Core)), and [model/SPEC.md](model/SPEC.md) is the same thing in prose. Two
of the theorems: every run ends with one result, and if the check finds nothing, the run drops
nothing.

## Install

You need Rust. From a clone:

```sh
cargo install --path .
```

That puts two programs in `~/.cargo/bin`: `nf` and `nf-lsp`, the language server.

| | |
|---|---|
| `nf file.nf` | runs the file and prints what it provides, with anything it dropped |
| `nf fmt a.nf b.nf` | formats files in place |
| `nf` | a prompt |

At the prompt a line is a term, `name = term;` keeps a name for later lines, and `:t term` asks
for the type instead of the value:

```text
> (#tea | #coffee), (#milk | #oat)
(#coffee | #tea), (#milk | #oat)
> half = (x :: Num) => x / 2;
(x :: Num) => x / 2
> half (10 | 20)
5 | 10
> :t half
Num -> Num
> half "ten"
!
Error: argument dropped: "ten" does not fit Num
```

## Neovim

This is the nice way to write nagelfluh: the value of whatever you are looking at is shown in
the buffer as you type. Neovim 0.11 or newer, `nf-lsp` on your `PATH`, and in `init.lua`:

```lua
vim.opt.runtimepath:append("~/src/nagelfluh/editors/nvim") -- where you cloned it
vim.lsp.enable("nagelfluh")
```

Open a `.nf` file. What it provides appears below its `provide`, and in normal mode the value of
the expression under the cursor appears below that expression:

```text
blender = (recipe :: Blendable*) => smoothie: recipe;

provide blender (#banana, (#berry | #chocolate))
= smoothie: (#banana, (#berry | #chocolate))
```

The last line is not in the file. Besides that you get the usual: drops as diagnostics, hover,
go to definition, completion (module members too), symbols and formatting. To format when you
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
| `#tea`, `1.5`, `"text"` | a name, a number, a text |
| `()`, `!` | the empty tuple; nothing at all |
| `a \| b`, `a & b` | either; what both are |
| `a, b` | each of `a` followed by each of `b`. Tuples are flat: `(1, 2), 3` is `1, 2, 3` |
| `{a}`, `l: a` | a box, which is how a tuple gets inside a tuple; a box with a label |
| `unbox a`, `a.l`, `a.0` | what a box holds; what the boxes labelled `l` hold; the first atom |
| `lift a`, `lower a` | `a` one level up, where it is a type; one level down |
| `#tea@1` | `lift #tea`, written short |
| `Num`, `Int`, `Text`, `Atom`, `Any` | the types that are already there |
| `T*` | any number of `T` in a row |
| `μ T. d` | a recursive type; `mu` if your keyboard has no `μ` |
| `e :: T` | the part of `e` that fits `T`. The rest is dropped and reported |
| `(x :: T) => e`, `x => e` | a function |
| `A -> B` | the type of a function |
| `f a` | application |
| `fold f a` | every box in `a`, innermost first, replaced by what `f` makes of it |
| `name = e;` | a definition |
| `use math;` | a module: a file beside this one, or one of the standard library's |
| `provide e` | what the file is worth |

Loosest to tightest: `::`, `|`, `&`, `,`, `l:`, `->`, application, `.l`. The whole grammar with
every rule behind it is in [model/SPEC.md](model/SPEC.md).

Things that surprise people:

- `&` only asks. It never reports anything. `::` and a function's parameter drop what does not
  fit, and each drop is reported.
- A function is checked where it is applied, with what it is applied to. One that is never
  applied is never checked.
- `x => e` takes data. A function that takes a function has to say so:
  `(f :: Num -> Num) => f (f 1)`.
- A function takes one value. A pair of functions is a record, not a function.
- Numbers are `f32`, computed the way a shader computes them. `1 / 0` is `inf`.

## Working on it

```sh
cargo test                                      # everything
cargo test -p nagelfluh-core                    # the core alone
cargo run --bin nf -- examples/hello_world.nf   # nf without installing it
cd model && lake build                          # the Lean proofs
```

```text
model/         the Lean core and SPEC.md, written from it. Where they differ, the Lean is right
core/          the core in Rust, nagelfluh-core: data, values, programs, running, checking
src/parse/     text to programs and back; the formatter
src/modules/   arithmetic and counting, as operations the core is given
src/native.rs  a module written in Rust
src/host.rs    where a `use` finds its module, and the cache
src/editor/    a checked file as the language server wants it
src/language/  the language server
src/bin/       nf, nf-lsp
modules/       the standard library, in nagelfluh: std.nf, math.nf
editors/nvim/  the Neovim side
tests/         one target per file
```

The core depends on nothing else here and has [its own README](core/README.md). `modules` and
`native` know the core's values. `parse` and `host` call each other, because a file's `use`
loads through the host and the host parses what it serves. `editor` sits on those two,
`language` on `editor`.

There are two ways to add to the language without touching the core: an `Operation`, which is a
function on data written in Rust, and a module, in Rust or as a `.nf` file, handed to a `Host`.

Every source file opens with what it is for and what it must not know, so start there. The
house style is [.claude/rules/style-rust.md](.claude/rules/style-rust.md).
