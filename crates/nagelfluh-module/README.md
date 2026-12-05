# nagelfluh-module

What a library needs to offer itself as a module of nagelfluh: the description of a module and
its declarations as plain data, with the functions that realise them.
No parser, no checker, no evaluator, no domain; its only dependency is `thiserror`.

## What a module is

A `Module` is a name, the names of the modules whose members its definitions use, and its
declarations. A program reads them qualified (`use audio;` then `audio.rms_curve`). A
`Declaration` is a name and one of:

| kind | what it is |
|---|---|
| `Type` | a base type (`Sound`); its values are opaque to the language |
| `Kind::Uncurried` | a `Constant` that takes its parameters as one record, each under its name (`f (a: 1.0, b: 2.0)`), so a record holding some of them dissolves into the argument |
| `Constant` | a function or value: its parameters (name, type, editor control), its result type, `widths` (the result width for other argument widths, for constants that work at every width), whether it is component-wise, and its realisations |
| `Given` | a value the host supplies, with its type and stage |
| `Definition` | source text in nagelfluh, a term that may name the declarations before it and the members of the modules required |

Realisations are a closed set, one per stage a value can live in, and a constant states the ones
it has: `fold` (at check time, on constants), `frame` (once per frame: numbers on the CPU, or one
value of a base type, a picture say, which the realisation may make on the GPU), `pixel` (a WGSL
expression with `{0}`, `{1}`, .. for the arguments, and helper WGSL emitted once), `track` (over
whole-track values, remembered by the declaration, its arguments and its inputs' identities),
`filter` (over a whole signal: the
numbers before the parameter of function type, the signal, then the time it is read at), and
`supplied` (the host supplies the value per frame; the language never computes it).

Types are data (`Type`: `Num w` for w numbers, a module's base type by name, functions). A
parameter that is a function from numbers to numbers takes a function of the program; a `frame`
realisation receives it as `Value::Function`: its WGSL (the declaration of a uniform struct and
the function, which takes one vector and that struct), the two names, the struct's members and
the uniform buffer of this frame. The text changes once per edit, the uniforms once per frame. Numbers are `f64`.

Editor metadata is plain data the language ignores: per parameter a `Control` (label, bounds,
step, unit, default, options, tooltip), and per declaration a tooltip.

## Handles

A whole-track or GPU value is a `Handle`: the name of the base type it inhabits, the module that
made it, an identity (a memo key), and a payload the language never looks into. Two modules
exchange a value by agreeing on the payload's Rust type, kept in a crate both depend on. `Handle::payload::<T>(wanted_by)` returns the payload, or `HandleError::WrongPayload`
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
        widths: None,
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
    };
    Module { name: "doubling".into(), requires: vec![], declarations: vec![declaration] }
}
```

The host hands it to the language: `nagelfluh::host::Host::new().with_native(module())`; a
program then writes `use doubling;` and `doubling.twice 1.5`.

## What the language reads

nagelfluh takes a constant whose parameters and result are numbers and that has a `fold` or a
`frame` realisation, as a builtin computed on the CPU (with `preserves_int` and `returns_int`
for `Int`); a `Definition`; and `Given`s, which make the module a function of the record of
them. `intrinsic` keeps a constant out of completions. A `Type`, an `Uncurried` constant and a
constant with no CPU realisation (`supplied`, or only `pixel`, `track` or `filter`) are not taken:
`Host::unmapped` lists them. The other realisations, handles and controls are for a host that
lowers programs or edits them.

## What a module must not do

- Depend on the language crate, or on another library to share a type: share payload types
  through a crate both depend on.
- Panic in a realisation: return a `RealisationError`.

## Commands

```sh
cargo test -p nagelfluh-module
```
