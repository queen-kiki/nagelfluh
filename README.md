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

## The repository

- `crates/nagelfluh`: the language: its kernel, surface syntax, module host, language server, and
  the binaries `nf` and `nf-lsp`. Its README says how it is built.
- `crates/nagelfluh-module`: what a library implements to offer itself as a module of the
  language; it depends on nothing of the language.
- `examples/hello_world.nf`: blenders.

The specification is `nagelfluh/SPEC.md` in the lean-playground repository, beside the Lean model
it is stated in. The code style is `.claude/rules/style-rust.md`.

## Commands

Run every test:

```sh
cargo test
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
