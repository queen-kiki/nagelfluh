---
paths:
  - "**/*.rs"
  - "**/README.md"
---

# Code style

Binding for all code in this repository. Where code departs from a rule, a comment there says
why. The examples are taken from, or modelled on, code here; "here today" marks code that still
departs, until it is fixed.

The aim: anyone opens a file, sees within a minute what it is for, and changes one thing without
reading the rest.

## Structure

### 1. One concept, one place

A concept of the language (a former, a kind of finding, an operator, a module) has one file
holding everything specific to it; its name appears elsewhere only where it is registered.

Bad: `fitting.rs` taking run types apart itself.

```rust
if let [run_type] = piece
    && let Some((Repeated, content)) = run_type.get::<Repeated>()
{
    return each_atom_within(word, content);
}
```

Good: the atom answers through hooks in its own file: a run type its content and the level of
a universe (`Symbol::run_content`, `universe_level`, in `repeated.rs`), a box whether it is
level-pure (`level_pure`, `boxed.rs`), a closure the part of it within another
(`part_within`, `closure.rs`); the operators' names, spellings and binding are one table,
`grammar::BINARY`.

### 2. Open sets are traits; closed sets are enums

Open: the language will gain members. Each implements a trait in its own file (a kind of atom
is a `Symbol`), or is a value collected by one registry (a host's modules, by name). Closed:
members fixed by the spec, such as the formers of a program or the kinds of finding; an enum
with exhaustive `match`es. Nothing selects behaviour by comparing names, and no trait wraps a
closed set.

Bad:

```rust
match primitive.name() {
    "add" => fold_add(arguments),
    "mul" => fold_mul(arguments),
    _ => Err(PrimitiveError::Unknown),
}
```

Good: `Program` is an enum, because the formers are the spec's closed list; a new kind of atom
states its own lift, what it holds, the runs it covers and its level (`Symbol::lift`, `holds`,
`covers_run`, `on_level`).

### 3. Trait objects at the seams, generics where the type is known

`dyn` where members are chosen at run time and collected: a `Term` holds an `Arc<dyn AnyNode>`.
Where the caller knows the type, a generic: `term.get::<Closure>()`. One or two type
parameters, with bounds that say what they are for; no type parameters on types the rest of the
code passes around.

### 4. Compute, describe, act

The kernel computes values from values; it does not print, read files or know about an editor.
What it finds is data (`Finding`, `Misfit`). The edges act: `render_findings` writes text, the
language server sends it, `nf` prints it.

Bad: `eprintln!("nothing fits at {place:?}")` in `apply.rs`.

Good: `record_misfit(FindingKind::NothingFits, Some(misfit(function, argument.clone())))` in
the kernel, turned into text by `render_findings`.

### 5. Files describe, commands act

A `.nf` file describes a value. What to do with it is a command: `nf file.nf` runs it, `nf fmt`
formats it, `nf-lsp` checks it as it is edited. Nothing a command does is switched by settings
inside the file.

Bad: `// nf: width 80` at the top of a file, read by the formatter.

### 6. Reuse by extraction

Before building anything larger than a helper, search the repository. What exists but does not
fit as it is gets extracted into the lowest module both users can depend on, with the narrow
interface both need, in its own commit before the feature. The second use is the trigger. One
code path per behaviour: the CLI, the language server and the editor's graph call the same
functions.

Bad: one helper, twice.

```rust
// fitting.rs
fn covers_runs(atom: &Term) -> bool {
    atom.covers_run(&[])
}

// side_by_side.rs
fn covers_runs(atom: &Term) -> bool {
    atom.covers_run(&[])
}
```

Good: one method beside the other questions an atom answers, `Term::covers_runs`, used by
every caller.

Signs a search was skipped: two functions with one name in different modules, a file called
`*_simple` or `*2`, a fix made in two places.

### 7. Public data, private invariants

A type that only describes (a finding, a misfit, an outline) has public fields and is built in
one expression. A type with an invariant has private fields and constructors that return it
valid. A term is a normal form: only the formers (`sum`, `tuple`, `boxed`, ...) build one, and
they normalise.

Bad: `Term::new(Sum, vec![a.clone(), a])`, a sum with a repeat.

Good: `sum(&[a.clone(), a])?`, which is `a`.

### 8. No flat module hierarchies

Files that must be coupled share a module; a subsystem that can stand apart gets a directory:
`kernel/algebra` (the formers of terms), `kernel/functions` (programs, closures, application,
checking), `kernel/machinery` (terms, evaluation, printing), `parse/`.

Bad: forty files directly in `src/`.

## Code

### 9. A function does one thing at one level

It reads as a short list of named steps, or it is one of them. Section comments inside a
function mean the sections should be functions. A function over 60 lines or a file over 300
says why in one sentence at its top.

Good: `findings.rs` starts its module comment with what it is and ends it with "Over 300 lines:
the kinds, what formers tell, the recorder and the reports are one vocabulary."

### 10. Errors are types that say what and where

Library code returns typed errors (`thiserror`); a binary may use a catch-all at the top. No
`unwrap`, `expect` or `panic!` on a path input can reach, except where the code guarantees it
and says so, and in tests.

Bad: `Err(format!("too many alternatives"))` from a function returning `Result<Term, String>`.

Good:

```rust
#[error("{at} has more than {limit} alternatives")]
TooManyAlternatives { at: Former, limit: usize },
```

and, where the code guarantees it:
`u32::try_from(self.places.len()).expect("fewer places than characters")`.

### 11. Numbers have names and one home

A literal in the middle of code is a decision nobody can find. A limit is a named constant with
a comment saying what it bounds.

Bad: `if words.len() == 1024 {`.

Good:

```rust
/// The most alternatives a normal form may have. Distribution multiplies their number, so this
/// bounds the work and memory of building one term.
pub const MAX_ALTERNATIVES: usize = 1024;
```

### 12. Names say what a thing is, in the language's words

Whole words, taken from the spec and the README: `alternatives`, `within`, `covers`, `part`,
`lift`, `closed`. A source's symbols only inside the function that implements its formula.

Bad: `RECORDER.with_borrow_mut(|r| { let r = r.as_mut().filter(|r| r.quiet == 0)?; .. })`.

Good: `RECORDER.with_borrow_mut(|recorder| ..)`.

### 13. Formatted and lint-clean

rustfmt with its defaults (100 columns) and no clippy warnings over all targets
(`cargo clippy --all-targets`). When and how to check is up to whoever changes the code. An
`#[allow(..)]` says why on its line.

### 14. A library for a problem, not for a line

A maintained crate where it replaces real code: chumsky (parsing), logos (lexing), ariadne
(reports), lsp-server (the language server), stacker (`deep`), blake3 (cache keys). Not for
twenty lines. The dependency list stays short enough to read.

## Writing

### 15. Comments: the role of a module, the reason for a choice, the source of a rule

Every module starts with what it is and what it must not know. Comments do not narrate the code
and do not record history; git does.

Good: "Knows programs and the formers; no kind of atom." (`evaluation.rs`)

Bad:

```rust
// loop over the alternatives
// changed after the reduction
```

### 16. Text a person reads: the fact, then stop

Findings, hovers, CLI output and error messages name the thing or state the fact in the fewest
plain words: `f is not defined`, `{at} has more than {limit} alternatives`. No explaining the
concept, no chained clauses. If it needs a second sentence, the interface is wrong.

Bad: `the name 'f' could not be resolved, because no definition, parameter or module in scope
provides it`.

### 17. The README states what is, for a person

The README is where the code is explained, written for a person reading it: what the code does
now, its parts, the direction of dependencies, the extension points and the commands, each
command run once. No history, no plans. Guidance lives there, not in `CLAUDE.md`.

Bad: a README naming files that no longer exist (`wgsl.rs`, `unknown.rs`,
`kernel/iterate.rs`).

## Tests

### 18. Tests check behaviour through the public interface

A test states a fact about what the code does for its user, through the crate's public API. It
builds its own fixtures and does not reach into private fields or internals.

Bad: `assert!(closure.environment.is_empty())`.

Good:

```rust
#[test]
fn a_function_holds_nothing_it_does_not_read() {
    let lambda = Program::lambda(Program::Constant(named("a", 1)), Program::Variable(0));
    let alone = evaluate(&lambda, &[]).unwrap();
    let among_others = evaluate(&lambda, &[named("b", 0), named("c", 0)]).unwrap();
    assert_eq!(alone, among_others);
}
```

### 19. Laws against the model

A former's laws are property-tested (proptest) against the set model in `tests/support`, by
their SPEC rule numbers, as `semiring.rs` ([2.1] to [3.9]) and `levels.rs` ([4.1] to [5.12])
do. A new former comes with its laws.

## The kernel

### 20. Cite the spec

A former's documentation cites the SPEC rules it implements in brackets, and where the kernel's
result differs from the model's, says how: larger, or "not shown".

Good:

```rust
/// The body on the fitting part of `argument`, as one whole value [13.3].

/// Whether the kernel can show that the closure `other` is within this one; `false` means
/// "not shown", never "shown not to be".
```

### 21. Deep walks go through `deep()`

Every recursion whose depth follows the depth of a term or a program runs inside
`deep(|| ..)` (`kernel/machinery/eval.rs`), which grows the stack when little is left; a
`Program` drops without recursing. Deep input then cannot overflow the stack.

Bad: `fn walk(program: &Program) { .. walk(inside) .. }` with nothing around the recursion.

Good: `Closing::program` (`program.rs`), whose `match` runs inside `deep`.

### 22. How a program was written is `Written`

What only says how a program was written (a definition's name, a lambda's scope, where a domain
is written) is a `Written<T>`, which equality ignores: programs written alike are equal, and
printing still has the names.

Good: `Program::Define { name: Written<Arc<str>>, .. }`, `Program::At(Written<Place>, ..)`,
`Closure { domain_written_at: Written<Option<Place>>, .. }`.

Bad: `Program::At(Place, ..)`, comparing its place, so that two closures written alike at
different places are two values.
