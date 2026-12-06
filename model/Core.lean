import Core.Value
import Core.Level
import Core.Linear
import Core.Universe
import Core.Continuous
import Core.Function
import Core.Arrow
import Core.Fold
import Core.Hedge
import Core.Machine
import Core.Recognised
import Core.Peano
import Core.Term
import Core.Terminates
import Core.Drops
import Core.Evaluator
import Core.EvaluatorLevel
import Core.EvaluatorEnds
import Core.Check

/-!
# The nagelfluh core

A term means a set of flat tuples of atoms. These files define that meaning and prove the laws
of the language in it; a law proved here holds in a model, so the laws cannot contradict each
other.

| file | |
|---|---|
| `Value` | atoms, tuples, values; `!`, `()`, `\|`, `&`, `,`; `within` |
| `Level` | levels, `lift`, `lower`, `::` |
| `Linear` | the formers that work tuple by tuple: boxes, labels, projection |
| `Universe` | `Atom`, `Atom@n`, `T*`, `Any`, `Univ n` |
| `Continuous` | what makes a former continuous |
| `Function` | functions as sets of steps: lambda and application |
| `Arrow` | `dom`, `cod`, fit, function types |
| `Fold` | `fold` and recursive types |
| `Hedge` | hedge types: the formers every type is written with, and their laws |
| `Machine` | hedge machines: `within`, `&` and "is it `!`" can be decided for what they recognise |
| `Recognised` | the formers of hedge types are recognised by machines |
| `Peano` | counting with `fold`: how a loop is checked |
| `Term` | the whole language: monotone, continuous, beta, one level up, checking |
| `Terminates` | an evaluator, given as rules, and the proof that every run ends with one result |
| `Drops` | a type error: where a run drops something that does not fit |
| `Evaluator` | the evaluator: data that filters, alternatives; a type error |
| `EvaluatorLevel` | in it, moving levels changes no run and moves no drop |
| `EvaluatorEnds` | in it, every run ends with one result |
| `Check` | a check without a drop means a run without a drop |

Build with `lake build`.
-/
