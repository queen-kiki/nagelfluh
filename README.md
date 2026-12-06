# nagelfluh

A small language whose terms denote sets of flat tuples of atoms. A value is a set, its type is a
set one level up, and a function is the set of its steps; checking a program is running it one
level up. A type error is a drop: a value met a type it does not fit, and the part was dropped.

```text
Fruit = lift (#banana | #apple | #berry);
Blendable = Fruit | #chocolate@1;
blender = (recipe :: Blendable*) => smoothie: recipe;
provide blender ((#banana | #apple), #chocolate)
```

gives `smoothie: ((#apple | #banana), #chocolate)`. `examples/hello_world.nf` goes on from
there: alternatives of functions, `&`, a recursive type and a `fold` over it.

The specification is `model/SPEC.md`. Each of its rules is a definition or a theorem of the Lean
core in `model/Core`, which it names; the Lean is right where the two differ. The proofs include
that every run ends with one result and that a check without a finding means a run without one.
`core/` is that core in Rust, the crate `nagelfluh-core`, with its own README; this crate is the
language around it: the syntax, modules, the formatter and the language server. The code style
is `.claude/rules/style-rust.md`.

## Commands

Run every test:

```sh
cargo test
```

Run the tests of the core alone:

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

Install `nf` and `nf-lsp` where an editor finds them:

```sh
cargo install --path .
```

## The repository

```text
core/          the crate nagelfluh-core: data, values, programs, running and checking
model/         the Lean core, model/Core, and SPEC.md, written from it
src/parse/     text to programs and back, the formatter, the outline
src/modules/   arithmetic and counting: the operations a host adds to the core
src/native.rs  a module made in Rust: values and definitions
src/host.rs    where modules come from, their cache
src/editor/    the checked projection the language server reads
src/language/  the language server
src/bin/       nf, nf-lsp
modules/       the standard library, std.nf and math.nf
examples/      hello_world.nf: blenders
tests/         one target per file; what they share in tests/support
```

The core depends on nothing here. `modules` and `native` know the core's values and its
`Operation`, the trait of an operation a host adds. `parse` and `host` call each other: a file's
`use`s load through the host, which parses the files it serves. `editor` sits on `parse` and
`host`, `language` on `editor`. Extension points: an `Operation`, and a module, native or a
file, given to a `Host`.

## The language

The SPEC's "How a term is written" has every former and how they bind; `core/README.md` says
how the core holds data, runs and checks. In short:

| written | is |
|---|---|
| `!`, `()`, `#x`, `#x@n`, `1.5`, `"a"` | nothing, the empty tuple, a name, a number, a text; `@n` is the level |
| `a \| b`, `a & b`, `a, b` | what either holds, what both hold, every concatenation |
| `{a}`, `l: a`, `unbox a`, `a.l`, `a.i` | boxes and what is taken out of them |
| `lift a`, `lower a` | one level up, one level down |
| `Num`, `Int`, `Text`, `Atom`, `Atom@n`, `Any`, `T*`, `μ T. d` | types: data one level up |
| `e :: T` | the part of `e` of type `T`; what is not is dropped, and found |
| `(x :: D) => e`, `x => e`, `A -> B`, `f a` | functions, their types, application |
| `fold f a` | every box of `a`, innermost first, replaced by what `f` gives for it |

`&` asks and drops nothing; `::` and an argument that does not fit a domain drop, and each drop
is a finding. Alternatives of functions take what any of them takes. A function takes one
value; a pair of functions is a record, not a function. `x => e` takes data only: a function
that takes a function writes its type, `(f :: Num -> Num) => ..`.

A check runs the program one level up, each `given` as some value of its type. A function is
checked where it is applied, with what it is applied to; a function that is never applied is
not checked.

## Modules and the host

`src/modules/` holds what this crate adds to the core as operations on data [21.2].
`arithmetic.rs`: the operators `add`, `sub`, `mul`, `div` and `neg`, which `+ - * /` apply, and
the math intrinsics, each computed on `f32` as a shader computes it (`arithmetic_table.rs`), on
numbers and on vectors of two to four. `counting.rs`: `nat n`, the chain of `n` boxes a `fold`
walks, and `NatTree`, their type [19]. Each is a function of the core around its operation; of a
type it gives the type of its results. The standard library is written in nagelfluh,
`modules/std.nf` and `modules/math.nf` (`modules::DIRECTORY`); `math.nf` reads the intrinsics
with `native use math;`.

A native module (`src/native.rs`) is made in Rust: a name and its members in order, each a value
the host made or a definition written in nagelfluh, which reads the core's names and the members
before it. Its value is the record of its members; a definition that fails is the module's
error.

A `Host` (`src/host.rs`) serves modules: the native ones it is given (`with_native`), files given
as text (`with_source`), the `.nf` files of directories (`with_directory`), the standard library
(`with_std`), and the directory of the open file (`serve_beside`). `use m;` is a definition of
`m` whose value is the module's; `native use m;` reads the native side of a module that is also a
file. A file is checked and then run; a file without givens provides its value, a file with
givens is a function from the record of them. A module is evaluated once per host; a file's
value is cached by the BLAKE3 hash of its text and of the modules it uses. A cycle of `use` is
`ModuleError::Cycle`. An unbound name that a loaded module provides says so.

## Surface syntax

`src/parse/` turns text into a program of the core and values back into text.

- `lex.rs` (logos): the tokens; `//` comments are tokens the formatter keeps. `grammar.rs`
  (chumsky): the grammar, written out at its top, into a syntax tree.
- `resolve.rs`: names to de Bruijn indices and the formers of the core. A name that is not
  bound is the environment's (`core_environment`: `Num`, `Int`, `Text`, `Any`, `Atom`,
  `NatTree`, `nat` and the operators): plain data is a constant, anything else, and a module
  from `use`, is a value the program reads from around it (`Parsed::read`). `unbox a` and
  `fold f a` are formers written as applications. `parse_term`, `parse_file`, `parse_line`, and
  `parse_file_recovering`, which keeps what parses around an error.
- `supply.rs`: `evaluate_parsed` runs a parsed program on values of its givens or checks it on
  their types (`Supply::Values`, `Supply::Types`); `evaluate_seen` also keeps the value at each
  place.
- `print.rs`: a value as syntax, which reads back where it can. Data is written by the core,
  without the alternatives another alternative holds. A function prints with its body; what it
  captured as its value when that is data, else by its name. `print_type` writes a checked type
  as people read one: the type of a literal as its base type (`1@1` as `Num`), a function as an
  arrow from the type it takes to the type it gives (`Num -> Num`). The editor, hovers, `nf`'s
  `:t` and a check's findings show types so.
- `format.rs` over `layout.rs` (Wadler's pretty printer): a file written again to `WIDTH` (100)
  columns, its comments kept.
- `render.rs`: errors and findings as text, with ariadne; `message` says a finding in words,
  `severity` what it matters: a drop is an error, a fold that did not settle a warning.
- `record.rs`: the fields of a record value: a module's members, the labels of a given.
- `outline.rs`: where the parts of a file are written, from the syntax tree alone, also for a file
  that does not parse; `uses_of` finds the uses of a definition.

## The language server

`src/editor/`: `editor_graph` projects a checked file for the language server: a node per given,
definition and the result, with its checked type and the findings in its statement; a
function's parameters; what the file provides and what each place is: a value where the check knows
it exactly, which is where no input is read, else a type. A function is looked into where it is
made, on some value of its domain, so that the places in its body have a type too.

`src/language/`: a `Document` answers diagnostics, hover, go to definition, symbols, completions
(module members too) and semantic tokens. `server.rs` speaks the protocol over a connection and
formats with the formatter, with the notification `nagelfluh/provided` and the request
`nagelfluh/preview` of its own; `lines.rs` counts places as an editor does (UTF-16).

The binaries: `nf` runs a file (`nf file.nf`), formats files in place (`nf fmt file.nf ..`), or
reads terms at a prompt (`nf`; `:t term` prints its checked type). `nf-lsp` is the language
server over standard input and output.

### Neovim

For Neovim 0.11 or newer, in `init.lua`, with `nf-lsp` installed: diagnostics, hover, go to
definition, completion and highlighting come from the server, a file is formatted when it is
written, and what it provides is shown below its `provide`.

```lua
-- Neovim reads `.nf` as nextflow; here it is nagelfluh.
vim.filetype.add({ extension = { nf = "nagelfluh" } })

-- What a file provides, shown as lines below its `provide`.
local provided = vim.api.nvim_create_namespace("nagelfluh.provided")

vim.lsp.config("nagelfluh", {
  cmd = { "nf-lsp" },
  filetypes = { "nagelfluh" },
  root_markers = { ".git" },
  handlers = {
    ["nagelfluh/provided"] = function(_, shown)
      local buffer = vim.uri_to_bufnr(shown.uri)
      vim.api.nvim_buf_clear_namespace(buffer, provided, 0, -1)
      if shown.line == vim.NIL then
        return
      end
      local lines = vim.tbl_map(function(row)
        return vim.tbl_map(function(piece)
          local kind = piece[2] ~= vim.NIL and "@lsp.type." .. piece[2] or "Comment"
          return { piece[1], kind }
        end, row)
      end, shown.rows)
      vim.api.nvim_buf_set_extmark(buffer, provided, shown.line, 0, { virt_lines = lines })
    end,
  },
})
vim.lsp.enable("nagelfluh")

vim.api.nvim_create_autocmd("FileType", {
  pattern = "nagelfluh",
  callback = function(event)
    vim.bo[event.buf].commentstring = "// %s"
    -- Format with the server on save.
    vim.api.nvim_create_autocmd("BufWritePre", {
      buffer = event.buf,
      callback = function()
        vim.lsp.buf.format({ name = "nagelfluh" })
      end,
    })
  end,
})
```

## Tests

| target | checks |
|---|---|
| `surface` | every former and boundary of binding as text: values, types, findings; printing and reading back; the example |
| `arithmetic`, `single` | the operators and intrinsics on values, vectors and types; numbers bit for bit as `f32` computes them |
| `modules` | the host, native modules, files with givens, the standard library |
| `editor` | the projection and the outline |
| `language_server`, `benchmark` | the server over a connection; one program end to end |
| `scale` | a long chain of definitions and a fold over a long chain of boxes, in time and without overflowing the stack |
| `manifest` | every test file is a target of the manifest |

The laws of the language against a set model, the facts of the Lean core on programs, the check
theorem on random programs, and that SPEC, Lean and code name the same rules are the tests of
the core, `core/tests`.
