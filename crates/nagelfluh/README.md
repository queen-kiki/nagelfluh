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

`alternatives.rs` is the view the rest reads: `alternatives(term)`, `covers` (when one
alternative covers another; atom by atom equality), `within(a, b)` and `same(a, b)` (within both
ways; `==` on terms is structural and depends on the order of a sum). A normal form has at most
`MAX_ALTERNATIVES` (1024) alternatives; more is `AlgebraError::TooManyAlternatives`, naming the
former and the part. Any node that is neither a tuple nor a sum is an atom, so a new kind of atom
is a new `Symbol`. Terms print in the spec's notation; `,` binds tighter than `|`.

## Machinery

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
kernel/   Term, Symbol, Param, Elim/Intro, evaluation, printing, Hint; atoms, tuples, sums,
          the alternatives view and within
```

The kernel depends on nothing else in the workspace. Extension point: a new `Symbol`.

`tests/semiring.rs` checks the formers against the set model of the Lean file and the laws [2.1] to [3.9] with `proptest`.

## Commands

```sh
cargo test -p nagelfluh
./check
```
