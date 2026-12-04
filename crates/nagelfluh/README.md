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
| `Univ n` | `universe.rs` | `univ(n)`: every tuple whose atoms are all on level n + 1; itself on level n + 1, so `e :: Univ n` when every atom of `e` is on level n |
| `t.i` | `project.rs` | `project(term, i)`: the atom at position `i` of each alternative, summed |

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
A sum drops an alternative covered by another, in either order of writing. Terms print in the spec's notation; `,` binds tighter than `|`.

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

`tests/semiring.rs` checks the formers against the set model of the Lean file and the laws [2.1] to [3.9] with `proptest`; `tests/levels.rs` does the same
for `lift`, literals, base types and `::` ([4.1] to [5.12]), `tests/boxes.rs` for boxes, labels
and projection ([4.6], [6.1] to [6.5], [8.1] to [8.13]), `tests/universes.rs` for universes
([7.1] to [7.9], and section 3 with universes in the terms). The model is `tests/support/`.

## Commands

```sh
cargo test -p nagelfluh
./check
```
