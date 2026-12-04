# nagelfluh

A small language whose terms denote sets of flat tuples of atoms. The specification is
`lean-playground/nagelfluh/SPEC.md`; its Lean model is the reference where the text is not precise.

## What is built

The general machinery of terms (`src/kernel/`):

- `Term`: a `Symbol` with its `Children`. The set of symbols is open; a former is a symbol in its
  own file.
- `Param`: a variable as a de Bruijn index, and substitution (`Term::replace`).
- `Elim` and `Intro`: an elimination paired with the symbol it eliminates.
- `evaluate`: strict evaluation by environments, with values shared by address in a session.
- Printing with sharing: a subterm reached twice prints once, as `$1`, after the root; cut at
  `MAX_PRINTED` characters.
- `Hint`: a name and a source span, ignored by equality.

The files of the parser, the scene compiler, the residual program, WGSL emission, the editor and the
modules are kept in `src/` but are not compiled.

## Architecture

```text
kernel/   Term, Symbol, Param, Elim/Intro, evaluation, printing, Hint
```

The kernel depends on nothing else in the workspace. Extension point: a new `Symbol`.

## Commands

```sh
cargo test -p nagelfluh
./check
```
