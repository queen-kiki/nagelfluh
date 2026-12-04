# nagelfluh-module

What a library needs to offer itself as a module of nagelfluh, the scene language: the
description of a module and its declarations as plain data, with the functions that realise them.
No parser, no checker, no evaluator, no domain; its only dependency is `thiserror`.

## What a module is

A `Module` is a name, the names of the modules it requires, and its declarations. A
`Declaration` is a name and one of:

| kind | what it is |
|---|---|
| `TypeFormer` | a base type (`Sound`, `Curve n`), with the number of `Nat` widths it takes |
| `Constant` | a function or value: its parameters (name, type, editor control), its result type or a typing rule that computes it, whether it is component-wise, and its realisations |
| `Given` | a value the host supplies, with its type and stage |
| `Definition` | source text in nagelfluh, checked against the declarations before it |

Realisations are a closed set, one per stage a value can live in, and a constant states the ones
it has: `fold` (at check time, on constants), `frame` (once per frame, on the CPU), `pixel` (a WGSL
expression with `{0}`, `{1}`, .. for the arguments, and helper WGSL emitted once), `track` (over
whole-track values, remembered by the declaration, its arguments and its inputs' identities), and
`image` (an image pass of the renderer, declared only).

Types are data (`Type`: `Nat`, `Bool`, `Num w`, a module's base type by name, functions, records,
boxes; a width is a literal or a named variable). A width-generic constant gives a `typing` rule
from argument types to the result type.

Editor metadata is plain data the language ignores: per parameter a `Control` (label, bounds,
step, unit, default, options, tooltip), and per declaration a tooltip and a `ColourRole`.

## Loading

`load(modules)` orders modules after those they require and reports, as a typed `LoadError`: a
required module that is missing, a name declared by two modules (naming both; a base type is
declared once, never merged), a base type a declaration uses that neither its module nor one it
requires declares, and requirements in a circle. Every name a loaded module declares is in scope
for programs.

## Handles

A whole-track or GPU value is a `Handle`: the name of the base type it inhabits, the module that
made it, an identity (a memo key), and a payload the language never looks into. Two modules
exchange a value by agreeing on the payload's Rust type, kept where both can name it without
depending on each other: `viz-data` for sound, spectra, curve and events, `viz-gpu` for fields and
images. `Handle::payload::<T>(wanted_by)` returns the payload, or `HandleError::WrongPayload`
naming the module that made it and the one that wanted it; it never panics.

## The smallest complete module

```rust
use std::sync::Arc;
use nagelfluh_module::*;

pub fn module() -> Module {
    let twice: Compute = Arc::new(|a| Ok(Value::scalar(2.0 * a[0].numbers().unwrap_or(&[0.0])[0])));
    let constant = Constant {
        parameters: vec![Parameter { name: "x".into(), ty: Type::num(1), control: Control::default() }],
        result: Type::num(1),
        typing: None,
        componentwise: false,
        realisations: Realisations {
            fold: Some(twice.clone()),
            frame: Some(twice),
            pixel: Some(Wgsl { expression: "(2.0 * {0})".into(), helper: None }),
            ..Realisations::default()
        },
    };
    let declaration = Declaration {
        name: "twice".into(),
        kind: Kind::Constant(constant),
        tooltip: Some("Doubles a number".into()),
        colour: ColourRole::Number,
    };
    Module { name: "doubling".into(), requires: vec![], declarations: vec![declaration] }
}
```

The host hands it to the language: `nagelfluh::environment::Environment::with_modules(vec![module()], &features)`.

## What a module must not do

- Depend on the language crate, or on another library to share a type: share payload types
  through `viz-data` or `viz-gpu`.
- Panic in a realisation: return a `RealisationError`.
- Declare a name another module declares.

## Commands

```sh
cargo test -p nagelfluh-module
```
