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

Bad: `resolve.rs` knowing what an operator computes.

```rust
if name == "add" {
    return Program::Operate { operator: addition(), level: 0, arguments };
}
```

Good: the operators' names, spellings and binding are one table, `grammar::BINARY`; what each
computes is its entry in `arithmetic_table.rs`; the resolver applies the environment's function
of that name. A kind of finding is a variant in `core/src/findings.rs` and its words in
`render.rs`; the rule of a former is its arm in `Runner::former`.

### 2. Open sets are traits; closed sets are enums

Open: the language will gain members. Each implements a trait in its own file (an operation a
host adds is an `Operation`), or is a value collected by one registry (a host's modules, by
name). Closed: members fixed by the spec, such as the formers of a program or the kinds of
finding; an enum with exhaustive `match`es. Nothing selects behaviour by comparing names, and
no trait wraps a closed set.

Bad:

```rust
match operator.name() {
    "add" => sum_of(arguments),
    "mul" => product_of(arguments),
    _ => Err(DataError::UnknownOperation),
}
```

Good: `Program` is an enum, because the formers are the spec's closed list; an operation of a
host states its own name, its result and whether it has one (`Operation::name`, `apply`,
`takes_all`).

### 3. Trait objects at the seams, generics where the type is known

`dyn` where members are chosen at run time and collected: an `Operator` holds an
`Arc<dyn Operation>`. Where the caller knows the type, a generic: `deep(|| ..)` takes the walk
as `impl FnOnce() -> T`. One or two type parameters, with bounds that say what they are for; no
type parameters on types the rest of the code passes around.

### 4. Compute, describe, act

The core computes values from values; it does not print, read files or know about an editor.
What it finds is data (`Finding`, `Misfit`). The edges act: `render_findings` writes text, the
language server sends it, `nf` prints it.

Bad: `eprintln!("nothing fits at {place:?}")` in `apply.rs`.

Good: `self.found(FindingKind::ArgumentDropped, Some(misfit))` in the core, turned into text
by `render_findings`.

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
// resolve.rs
fn record_fields(type_of: &Value) -> Option<Vec<(String, Value)>> { .. }

// host.rs
fn labels(value: &Value) -> Vec<String> { .. }
```

Good: one module for what both read out of a record, `parse/record.rs` (`fields`, `labels`,
`record`), used by the resolver and the host.

Signs a search was skipped: two functions with one name in different modules, a file called
`*_simple` or `*2`, a fix made in two places.

### 7. Public data, private invariants

A type that only describes (a finding, a misfit, an outline) has public fields and is built in
one expression. A type with an invariant has private fields and constructors that return it
valid. Data is a normal form: only the formers (`sum`, `tuple`, `boxed`, ...) build it, and
they normalise.

Bad: `Data { alternatives: vec![a.clone(), a] }`, a sum with a repeat.

Good: `a.sum(&a)`, which is `a`.

### 8. No flat module hierarchies

Files that must be coupled share a module; a subsystem that can stand apart gets a directory,
or a crate when nothing else is needed to use it: `core/src/data` (sets of tuples and their
formers), `core/src/value` (values and fitting), `core/src/run` (the rules, application,
`fold`), `src/parse`.

Bad: forty files directly in `src/`.

## Code

### 9. A function does one thing at one level

It reads as a short list of named steps, or it is one of them. Section comments inside a
function mean the sections should be functions. A function over 60 lines or a file over 300
says why in one sentence at its top.

Good: `resolve.rs` starts its module comment with what it is and ends it with "Over 300 lines:
one walk over the syntax tree, a case per construct."

### 10. Errors are types that say what and where

Library code returns typed errors (`thiserror`); a binary may use a catch-all at the top. No
`unwrap`, `expect` or `panic!` on a path input can reach, except where the code guarantees it
and says so, and in tests.

Bad: `Err(format!("too many alternatives"))` from a function returning `Result<Data, String>`.

Good:

```rust
#[error("more than {limit} alternatives")]
TooManyAlternatives { limit: usize },
```

and, where the code guarantees it:
`u32::try_from(self.places.len()).expect("fewer places than characters")`.

### 11. Numbers have names and one home

A literal in the middle of code is a decision nobody can find. A limit is a named constant with
a comment saying what it bounds.

Bad: `if shared.len() > 4096 {`.

Good:

```rust
/// The most alternatives one piece of data may have. `,` and `&` multiply their number, so this
/// bounds the work and memory of building one piece.
pub const MAX_ALTERNATIVES: usize = 4096;
```

### 12. Names say what a thing is, in the language's words

Whole words, taken from the spec and the README: `alternatives`, `within`, `fit`, `lost`,
`lift`, `known`. A source's symbols only inside the function that implements its formula.

Bad: `parsed.givens.iter().map(|g| CheckGiven::Type(g.type_of.clone()))`.

Good: `givens.map(|given| CheckGiven::Type(given.type_of.clone()))`.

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

Good: "Knows data only as constants, and nothing of values." (`program.rs`)

Bad:

```rust
// loop over the alternatives
// changed after the reduction
```

### 16. Text a person reads: the fact, then stop

Findings, hovers, CLI output and error messages name the thing or state the fact in the fewest
plain words: `f is not defined`, `more than {limit} alternatives`. No explaining the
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
fn a_function_given_where_data_is_wanted_is_dropped() {
    let takes_data = identity(name("a"));
    let ran = run(&apply(takes_data, identity(name("b"))), &[]).unwrap();
    assert_eq!(kinds(&ran), [FindingKind::ArgumentDropped]);
}
```

### 19. Laws against the model

A former's laws are property-tested (proptest) against the set model in `core/tests/support`,
by their SPEC rule numbers, as `core/tests/data.rs` does ([1.5] to [1.10], [5.6], [8.1]). A
new former comes with its laws.

## The core

### 20. Cite the spec

A former's documentation cites the SPEC rules it implements in brackets, and where the core's
result differs from the model's, says how: larger, or "not shown". `core/tests/spec.rs` holds
the numbers in the SPEC, the Lean core and the code to each other.

Good:

```rust
/// The program moved `by` levels: every constant and every operation in it moved [22.10].

/// Whether every tuple of `self` is in `other`, as far as this can show it.
```

### 21. Deep walks go through `deep()`

Every recursion whose depth follows the depth of data, a value or a program runs inside
`deep(|| ..)` (`core/src/deep.rs`), which grows the stack when little is left; a `Program`,
an `Environment` and `Data` drop without recursing. Deep input then cannot overflow the stack.

Bad: `fn walk(program: &Program) { .. walk(inside) .. }` with nothing around the recursion.

Good: `Program::shifted` (`program.rs`), whose `match` runs inside `deep`.

### 22. How a program was written is `Written`

What only says how a program was written (a definition's name, a parameter's name, where a
part is written) is a `Written<T>`, which equality ignores: programs written alike are equal,
and printing still has the names.

Good: `Program::Define { name: Written<Arc<str>>, .. }`, `Program::At(Written<Place>, ..)`,
`Closure { parameter: Written<Arc<str>>, .. }`.

Bad: `Program::At(Place, ..)`, comparing its place, so that two closures written alike at
different places are two values.
