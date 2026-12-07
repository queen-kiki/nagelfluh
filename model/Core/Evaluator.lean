/-!
# The evaluator

How a term is run: values, how a value meets a type, the rules, and what a type error is.

## Data

Data is a set of tuples in the other files. The evaluator only needs what it does with data,
so it takes any `D` with an order `le` (within), a least element `bot` (`!`), `inf` (`&`),
`sup` (`|`) and a way to move levels, `sh` (`Data`). Operations on data are any that grow with
their arguments (`Op`): `,` and `&` and `|` are such operations, and so are boxing and opening.

## Values

A value is

- `data d k`: data. `k` says whether the value is known exactly. A run only ever makes known
  data. A check runs the same program with some inputs replaced by their types; such an input
  is `data T false`: something within `T`, not known further. An input that may be missing is
  `maybe (data T false)`.
- `pair`, `box`: a record that holds a function. A record of plain data is data. A record
  with a part that is nothing is nothing, as `a, ! = !` and `{!} = !` say for data (`mkPair`,
  `mkBox`).
- `alt a b`: `a | b` when a side is not data, such as two functions.
- `maybe a`: `a`, or nothing. Only a check makes it, when a function is given an argument that
  may be nothing.
- `clo`: the value of a lambda; `cast g t`: the function `g` restricted to the type `t`;
  `arrow a b`: the type `A -> B`; `some t`: some function of the type `t`, of which nothing
  else is known.

Every value can be used as a type. Data is a type of data; a pair or a box is the type of pairs
or boxes of its parts; and any function is a function type: it takes what its domain takes, and
the type of the result is what it gives for the argument. `A -> B` gives `B` whatever the
argument is, so a function type may depend on its argument.

## Fitting

`fit t v` is the part of `v` that fits the type `t`:

- data meets the data in `t` (`inf`); the result is known when both are, something when all
  of it is within data that is known, and else it may be nothing (`fitData`);
- a pair meets a pair type side by side, a box a box type; when a side does not fit, the
  pair does not;
- a function `g` meets a function type `t` as `cast g t`, which takes what both take
  (`narrow`); where they take nothing in common it is nothing (`mkCast`);
- alternatives and `maybe` are fitted part by part;
- anything else gives nothing.

`Lost t v` says fitting loses something of `v`: a part of `v` is not taken by `t`, or `t` is not
known exactly and `v` is something. A fit against a type that is only bounded proves nothing.

`Unfit t v` says `v` does not fit `t`: the fit loses something, or a function in `v` does not
keep the contract of a function type in `t`. That is settled where the function is fitted:
restricted to the type and given something the type takes (`someOf`), the functions must take
it, drop nothing, and give what the type of the result takes (`UnfitFn`). Where the type of
the result depends on the argument and is not known yet, the result is settled at the call.

## The rules

`Eval e ρ r`: the term `e` in the environment `ρ` has the result `r`. `Apply f a r`: `f a = r`.
`Run f p r`: the function `f` on a parameter `p` already fitted to its domain. `Res t p s`: the
function type `t` gives results of type `s` for `p`.

A function given nothing gives nothing. Given a parameter that may be nothing, its result may be
nothing (`opt`). A pair of functions is not a function.

`fold f a` folds the data in `a`: every box, innermost first, is replaced by what `f` gives for
it. What that means for data is part of `Data` (`foldD`); the rule asks `f` about every piece
of data and computes the fold from the answers. It also asks `f` about something within every
piece: where `f` gives something for each piece it is handed, the fold of something is
something. A recursive type is data too: the least fixed
point of an operation on data (`Op.mu`), so it needs no rule.

SPEC sections 21 to 25.
-/

namespace Nagelfluh.Evaluator

/-! ## Data -/

/-- What the evaluator needs of data [21.1]. -/
class Data (D : Type) where
  /-- within -/
  le : D → D → Prop
  /-- `!` -/
  bot : D
  /-- `&` -/
  inf : D → D → D
  /-- `|` -/
  sup : D → D → D
  /-- moved `k` levels -/
  sh : Int → D → D
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  bot_le : ∀ a, le bot a
  inf_le_left : ∀ a b, le (inf a b) a
  inf_le_right : ∀ a b, le (inf a b) b
  le_inf : ∀ {a b c}, le c a → le c b → le c (inf a b)
  le_sup_left : ∀ a b, le a (sup a b)
  le_sup_right : ∀ a b, le b (sup a b)
  sup_le : ∀ {a b c}, le a c → le b c → le (sup a b) c
  /-- `&` distributes over `|`. -/
  inf_sup_le : ∀ a b c, le (inf a (sup b c)) (sup (inf a b) (inf a c))
  sh_zero : ∀ d, sh 0 d = d
  sh_add : ∀ j k d, sh k (sh j d) = sh (j + k) d
  sh_mono : ∀ k {a b}, le a b → le (sh k a) (sh k b)
  /-- The least fixed point of an operation on data: a recursive type. -/
  lfp : (D → D) → D
  lfp_mono : ∀ {f g : D → D}, (∀ x, le (f x) (g x)) → le (lfp f) (lfp g)
  lfp_le : ∀ {f : D → D} {a : D}, le (f a) a → le (lfp f) a
  lfp_fix : ∀ {f : D → D}, (∀ {a b : D}, le a b → le (f a) (f b)) → f (lfp f) = lfp f
  /-- `foldD h d`: every box in `d`, innermost first, replaced by what `h` gives for it. -/
  foldD : (D → D) → D → D
  /-- `foldNeeds h d`: everything `h` is given while `d` is folded with it. -/
  foldNeeds : (D → D) → D → D
  foldD_mono : ∀ {h h' : D → D} {d d' : D}, (∀ x, le (h x) (h' x)) → le d d' →
    le (foldD h d) (foldD h' d')
  foldNeeds_mono : ∀ {h h' : D → D} {d d' : D}, (∀ x, le (h x) (h' x)) → le d d' →
    le (foldNeeds h d) (foldNeeds h' d')
  sh_foldD : ∀ k (h : D → D) (d : D),
    sh k (foldD h d) = foldD (fun x => sh k (h (sh (-k) x))) (sh k d)
  sh_foldNeeds : ∀ k (h : D → D) (d : D),
    sh k (foldNeeds h d) = foldNeeds (fun x => sh k (h (sh (-k) x))) (sh k d)
  /-- `foldGiven h d x`: `x` is one of the pieces `h` is given while `d` is folded with it: a
  box whose content is folded. -/
  foldGiven : (D → D) → D → D → Prop
  /-- Every piece given is within all that is given. -/
  foldGiven_le : ∀ {h : D → D} {d x : D}, foldGiven h d x → le x (foldNeeds h d)
  /-- Folding more with a bigger function gives it, for every piece, a piece that holds it. -/
  foldGiven_mono : ∀ {h h' : D → D} {d d' x : D}, (∀ x, le (h x) (h' x)) → le d d' →
    foldGiven h d x → ∃ x', foldGiven h' d' x' ∧ le x x'
  /-- A fold of something is something, when `h` gives something for every piece it is given
  that is something. -/
  foldD_some : ∀ {h : D → D} {d : D}, d ≠ bot →
    (∀ x, foldGiven h d x → x ≠ bot → h x ≠ bot) → foldD h d ≠ bot
  sh_foldGiven : ∀ k (h : D → D) (d x : D),
    foldGiven (fun y => sh k (h (sh (-k) y))) (sh k d) x ↔ foldGiven h d (sh (-k) x)

open Data

/-- An operation on data: bigger arguments, bigger result [21.2]. -/
structure Op (D : Type) [Data D] where
  run : D → D → D
  mono : ∀ {a a' b b' : D}, le a a' → le b b' → le (run a b) (run a' b')

/-- `μ x. o x y`: the recursive type that `o` describes, for each `y`. A recursive type is
data, and making one is an operation on data like any other [21.3]. -/
def Op.mu {D : Type} [Data D] (o : Op D) : Op D where
  run := fun y _ => lfp (fun x => o.run x y)
  mono := fun h _ => lfp_mono (fun x => o.mono (le_refl x) h)

/-- A recursive type is what its description gives for it [21.3]. -/
theorem Op.mu_fix {D : Type} [Data D] (o : Op D) (y z : D) :
    o.run ((Op.mu o).run y z) y = (Op.mu o).run y z :=
  lfp_fix (f := fun x => o.run x y) (fun h => o.mono h (le_refl y))

/-! ## Terms and values -/

/-- A term. Variables are counted from the nearest binder [22.1]. -/
inductive Term (D : Type) [Data D] where
  | var (i : Nat)
  /-- A constant: a name, a number, a type of data. -/
  | const (d : D)
  | pair (a b : Term D)
  | fst (e : Term D)
  | snd (e : Term D)
  | box (e : Term D)
  | unbox (e : Term D)
  /-- An operation on data, such as `,` or `&`. -/
  | prim (o : Op D) (a b : Term D)
  /-- `a | b` -/
  | sum (a b : Term D)
  /-- `e :: T`, with `T` on the level of `e` -/
  | ascribe (e T : Term D)
  /-- `x = v; e` -/
  | define (v e : Term D)
  /-- `(x :: T) => e`, with `T` on the level of `x` -/
  | lam (T e : Term D)
  /-- `A -> B` -/
  | arrow (a b : Term D)
  | app (f a : Term D)
  /-- `fold f a`: every box in `a`, innermost first, replaced by what `f` gives for it. -/
  | fold (f a : Term D)
  /-- `e` moved `k` levels: `lift e` is `moved 1 e`. -/
  | moved (k : Int) (e : Term D)

/-- A value. An environment is a value too: pairs nested to the right [22.2]. -/
inductive Val (D : Type) [Data D] where
  /-- Data; `known` says it is exactly `d`, otherwise it is some value within `d`. -/
  | data (d : D) (known : Bool)
  | pair (a b : Val D)
  | box (a : Val D)
  /-- `a | b` -/
  | alt (a b : Val D)
  /-- `a`, or nothing. -/
  | maybe (a : Val D)
  /-- The value of a lambda: its domain, its body, the environment it was made in. -/
  | clo (dom : Val D) (body : Term D) (env : Val D)
  /-- The function `f` restricted to the type `t`. -/
  | cast (f t : Val D)
  /-- The type `A -> B`. -/
  | arrow (a b : Val D)
  /-- Some function of the type `t`: nothing is known of it but its type. -/
  | some (t : Val D)

variable {D : Type} [Data D]

theorem if_yes {c : Prop} {_ : Decidable c} {α : Sort _} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem if_no {c : Prop} {_ : Decidable c} {α : Sort _} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- Nothing, known [22.5]. -/
def Val.nothing : Val D := .data bot true

/-- The value is a function [22.3]. -/
def Val.isFun : Val D → Bool
  | .clo _ _ _ => true
  | .cast _ _ => true
  | .arrow _ _ => true
  | .some _ => true
  | _ => false

def Val.isArrow : Val D → Bool
  | .arrow _ _ => true
  | _ => false

/-- Every part of the value is known exactly [22.4]. -/
def Val.known : Val D → Bool
  | .data _ k => k
  | .pair a b => a.known && b.known
  | .box a => a.known
  | .alt a b => a.known && b.known
  | .maybe _ => false
  | .clo d _ ρ => d.known && ρ.known
  | .cast g t => g.known && t.known
  | .arrow a b => a.known && b.known
  | .some _ => false

/-- The value is nothing [22.5]. -/
def Val.absent : Val D → Prop
  | .data d _ => d = bot
  | .alt a b => a.absent ∧ b.absent
  | .maybe a => a.absent
  | _ => False

/-- The value is certainly something [22.5]. -/
def Val.present : Val D → Prop
  | .data d _ => d ≠ bot
  | .alt a b => a.present ∨ b.present
  | .maybe _ => False
  | _ => True

/-- The data in a value: all its alternatives that are data [22.6]. -/
def Val.dpart : Val D → D
  | .data d _ => d
  | .alt a b => sup a.dpart b.dpart
  | .maybe a => a.dpart
  | _ => bot

/-- The data in a value is known exactly [22.6]. -/
def Val.dknown : Val D → Bool
  | .data _ k => k
  | .alt a b => a.dknown && b.dknown
  | .maybe _ => false
  | _ => true

/-- `v`, or nothing [22.7]. -/
def opt : Val D → Val D
  | .maybe a => .maybe a
  | v => .maybe v

/-- The value when it is something: of a value that may be nothing, the value. A function that
may be nothing takes, where it is one, what the function takes; where it is nothing, applying it
drops nothing [25.7]. -/
def Val.sure : Val D → Val D
  | .maybe a => a.sure
  | v => v

/-- Data fitted at the type `t`: what it shares with the data in `t`. Known when both are.
Something, when all of it is within data that is known; else it may be nothing [23.1]. -/
noncomputable def fitData (t : Val D) (d : D) (k : Bool) : Val D :=
  open Classical in
  if (k && t.dknown) = true then .data (inf d t.dpart) true
  else if t.dknown = true ∧ le d t.dpart then .data (inf d t.dpart) false
  else .maybe (.data (inf d t.dpart) false)

theorem fitData_known {t : Val D} {d : D} {k : Bool} (h : (k && t.dknown) = true) :
    fitData t d k = .data (inf d t.dpart) true := by
  unfold fitData; rw [if_yes h]

theorem fitData_some {t : Val D} {d : D} {k : Bool} (h : ¬ (k && t.dknown) = true)
    (hs : t.dknown = true ∧ le d t.dpart) : fitData t d k = .data (inf d t.dpart) false := by
  unfold fitData
  rw [if_no h]
  rw [if_yes hs]

theorem fitData_maybe {t : Val D} {d : D} {k : Bool} (h : ¬ (k && t.dknown) = true)
    (hs : ¬ (t.dknown = true ∧ le d t.dpart)) :
    fitData t d k = .maybe (.data (inf d t.dpart) false) := by
  unfold fitData
  rw [if_no h]
  rw [if_no hs]

theorem fitData_forms (t : Val D) (d : D) (k : Bool) :
    fitData t d k = .data (inf d t.dpart) true ∨
    fitData t d k = .data (inf d t.dpart) false ∨
    fitData t d k = .maybe (.data (inf d t.dpart) false) := by
  by_cases h : (k && t.dknown) = true
  · exact Or.inl (fitData_known h)
  · by_cases hs : t.dknown = true ∧ le d t.dpart
    · exact Or.inr (Or.inl (fitData_some h hs))
    · exact Or.inr (Or.inr (fitData_maybe h hs))

theorem fitData_cases (t : Val D) (d : D) (k : Bool) (X : Val D → Prop)
    (hd : ∀ m k, X (.data m k)) (hm : ∀ m, X (.maybe (.data m false))) : X (fitData t d k) := by
  by_cases h : (k && t.dknown) = true
  · rw [fitData_known h]; exact hd _ _
  · by_cases hs : t.dknown = true ∧ le d t.dpart
    · rw [fitData_some h hs]; exact hd _ _
    · rw [fitData_maybe h hs]; exact hm _

/-- A type narrowed to the data that `G` takes: its data met with the data in `G` [22.3]. -/
noncomputable def narrow (G : Val D) : Val D → Val D
  | .data x k => fitData G x k
  | .alt a b => .alt (narrow G a) (narrow G b)
  | .maybe a => opt (narrow G a)
  | t => t

/-- What a function takes. A restricted function takes what both the function and the type
take. For a function that may be nothing, that may be nothing too [22.3]. -/
noncomputable def Val.dom : Val D → Val D
  | .clo d _ _ => d
  | .cast g t => narrow g.dom t.dom
  | .arrow a _ => a
  | .some t => t.dom
  | .alt a b => .alt a.dom b.dom
  | .maybe a => .maybe a.dom
  | _ => .nothing

/-- [22.8] -/
def Val.fst : Val D → Val D
  | .pair a _ => a
  | .alt a b => .alt a.fst b.fst
  | .maybe a => opt a.fst
  | .data _ k => .data bot k
  | _ => .nothing

/-- [22.8] -/
def Val.snd : Val D → Val D
  | .pair _ b => b
  | .alt a b => .alt a.snd b.snd
  | .maybe a => opt a.snd
  | .data _ k => .data bot k
  | _ => .nothing

/-- [22.8] -/
def Val.unbox : Val D → Val D
  | .box a => a
  | .alt a b => .alt a.unbox b.unbox
  | .maybe a => opt a.unbox
  | .data _ k => .data bot k
  | _ => .nothing

/-- Variable `i` of an environment [22.8]. -/
def lookup : Val D → Nat → Val D
  | .pair x _, 0 => x
  | .pair _ ρ, i + 1 => lookup ρ i
  | .maybe ρ, i => opt (lookup ρ i)
  | _, _ => .nothing

/-- The data in a value is certainly something [22.6]. -/
def Val.dsome : Val D → Prop
  | .data d _ => d ≠ bot
  | .alt a b => a.dsome ∨ b.dsome
  | _ => False

/-- The operation gives something whenever it is given something [21.5]. -/
def Op.total (o : Op D) : Prop := ∀ a b : D, a ≠ bot → b ≠ bot → o.run a b ≠ bot

/-- An operation on data works on the data in its arguments. Known arguments give a known
result. Else the result is something within what the operation gives for the bounds, when the
operation always gives something and the arguments are something; else that, or nothing
[22.9]. -/
noncomputable def primV (o : Op D) (x y : Val D) : Val D :=
  open Classical in
  if (x.dknown && y.dknown) = true then .data (o.run x.dpart y.dpart) true
  else if o.total ∧ x.dsome ∧ y.dsome then .data (o.run x.dpart y.dpart) false
  else .maybe (.data (o.run x.dpart y.dpart) false)

theorem primV_known {o : Op D} {x y : Val D} (h : (x.dknown && y.dknown) = true) :
    primV o x y = .data (o.run x.dpart y.dpart) true := by
  simp [primV, h]

theorem primV_some {o : Op D} {x y : Val D} (h : ¬ (x.dknown && y.dknown) = true)
    (hs : o.total ∧ x.dsome ∧ y.dsome) : primV o x y = .data (o.run x.dpart y.dpart) false := by
  unfold primV
  rw [if_no h]
  rw [if_yes hs]

theorem primV_maybe {o : Op D} {x y : Val D} (h : ¬ (x.dknown && y.dknown) = true)
    (hs : ¬ (o.total ∧ x.dsome ∧ y.dsome)) :
    primV o x y = .maybe (.data (o.run x.dpart y.dpart) false) := by
  unfold primV
  rw [if_no h]
  rw [if_no hs]

theorem primV_forms (o : Op D) (x y : Val D) :
    primV o x y = .data (o.run x.dpart y.dpart) true ∨
    primV o x y = .data (o.run x.dpart y.dpart) false ∨
    primV o x y = .maybe (.data (o.run x.dpart y.dpart) false) := by
  by_cases h : (x.dknown && y.dknown) = true
  · exact Or.inl (primV_known h)
  · by_cases hs : o.total ∧ x.dsome ∧ y.dsome
    · exact Or.inr (Or.inl (primV_some h hs))
    · exact Or.inr (Or.inr (primV_maybe h hs))

/-- What holds of data and of data that may be nothing holds of the result of an operation. -/
theorem primV_cases (o : Op D) (x y : Val D) (X : Val D → Prop) (hd : ∀ m k, X (.data m k))
    (hm : ∀ m, X (.maybe (.data m false))) : X (primV o x y) := by
  by_cases h : (x.dknown && y.dknown) = true
  · rw [primV_known h]; exact hd _ _
  · by_cases hs : o.total ∧ x.dsome ∧ y.dsome
    · rw [primV_some h hs]; exact hd _ _
    · rw [primV_maybe h hs]; exact hm _

/-- Every result is known data [24.12]. -/
noncomputable def allKnown (r : D → Val D) : Bool :=
  open Classical in decide (∀ x, (r x).dknown = true)

/-- The fold of `av` is certainly something: `av` is, and the function gives something for
every piece it is given that is something. `s x` is what the function gives for something
within `x` [24.12]. -/
def foldSome (av : Val D) (r s : D → Val D) : Prop :=
  av.dsome ∧ ∀ x, foldGiven (fun x => (r x).dpart) av.dpart x → x ≠ bot → (s x).dsome

/-- The fold of the data in `av`, when `r x` is what the function gives for `x` and `s x` what
it gives for something within `x`. Known when `av` and every answer are. Else something, when
the fold is certainly something; else that, or nothing [24.12]. -/
noncomputable def foldV (av : Val D) (r s : D → Val D) : Val D :=
  open Classical in
  if (av.dknown && allKnown r) = true then .data (foldD (fun x => (r x).dpart) av.dpart) true
  else if foldSome av r s then .data (foldD (fun x => (r x).dpart) av.dpart) false
  else .maybe (.data (foldD (fun x => (r x).dpart) av.dpart) false)

theorem foldV_known {av : Val D} {r s : D → Val D} (h : (av.dknown && allKnown r) = true) :
    foldV av r s = .data (foldD (fun x => (r x).dpart) av.dpart) true := by
  unfold foldV; rw [if_yes h]

theorem foldV_some {av : Val D} {r s : D → Val D} (h : ¬ (av.dknown && allKnown r) = true)
    (hs : foldSome av r s) :
    foldV av r s = .data (foldD (fun x => (r x).dpart) av.dpart) false := by
  unfold foldV
  rw [if_no h]
  rw [if_yes hs]

theorem foldV_maybe {av : Val D} {r s : D → Val D} (h : ¬ (av.dknown && allKnown r) = true)
    (hs : ¬ foldSome av r s) :
    foldV av r s = .maybe (.data (foldD (fun x => (r x).dpart) av.dpart) false) := by
  unfold foldV
  rw [if_no h]
  rw [if_no hs]

theorem foldV_forms (av : Val D) (r s : D → Val D) :
    foldV av r s = .data (foldD (fun x => (r x).dpart) av.dpart) true ∨
    foldV av r s = .data (foldD (fun x => (r x).dpart) av.dpart) false ∨
    foldV av r s = .maybe (.data (foldD (fun x => (r x).dpart) av.dpart) false) := by
  by_cases h : (av.dknown && allKnown r) = true
  · exact Or.inl (foldV_known h)
  · by_cases hs : foldSome av r s
    · exact Or.inr (Or.inl (foldV_some h hs))
    · exact Or.inr (Or.inr (foldV_maybe h hs))

theorem foldV_cases (av : Val D) (r s : D → Val D) (X : Val D → Prop)
    (hd : ∀ m k, X (.data m k)) (hm : ∀ m, X (.maybe (.data m false))) : X (foldV av r s) := by
  rcases foldV_forms av r s with e | e | e <;> rw [e]
  · exact hd _ _
  · exact hd _ _
  · exact hm _

/-- Everything the function is given while `av` is folded: some value within it [25.13]. -/
def needsV (av : Val D) (r : D → Val D) : Val D :=
  .maybe (.data (foldNeeds (fun x => (r x).dpart) av.dpart) false)

/-- What is certainly something is itself when it is something. -/
theorem sure_of_present {v : Val D} (h : v.present) : v.sure = v := by
  cases v <;> first | rfl | exact h.elim

/-! ## Records are strict -/

theorem not_present_of_absent : ∀ {v : Val D}, v.absent → ¬ v.present
  | .data _ _, h, hp => hp h
  | .alt a b, h, hp =>
    hp.elim (not_present_of_absent (v := a) h.1) (not_present_of_absent (v := b) h.2)
  | .maybe _, _, hp => hp
  | .pair _ _, h, _ => h
  | .box _, h, _ => h
  | .clo _ _ _, h, _ => h
  | .cast _ _, h, _ => h
  | .arrow _ _, h, _ => h
  | .some _, h, _ => h

/-- The pair of two values. Nothing when a side is nothing, as `a, ! = !`; the pair when both
sides are certainly something; else the pair, or nothing [22.11]. -/
noncomputable def mkPair (x y : Val D) : Val D :=
  open Classical in
  if x.absent ∨ y.absent then .nothing
  else if x.present ∧ y.present then .pair x y
  else .maybe (.pair x y)

/-- The box around a value. Nothing when the value is nothing, as `{!} = !`; the box when it is
certainly something; else the box, or nothing [22.11]. -/
noncomputable def mkBox (x : Val D) : Val D :=
  open Classical in
  if x.absent then .nothing
  else if x.present then .box x
  else .maybe (.box x)

theorem mkPair_none {x y : Val D} (h : x.absent ∨ y.absent) : mkPair x y = .nothing := by
  simp [mkPair, h]

theorem mkPair_some {x y : Val D} (hx : x.present) (hy : y.present) :
    mkPair x y = .pair x y := by
  have hn : ¬ (x.absent ∨ y.absent) :=
    fun h => h.elim (fun h => not_present_of_absent h hx) (fun h => not_present_of_absent h hy)
  simp [mkPair, hn, hx, hy]

theorem mkPair_maybe {x y : Val D} (hn : ¬ (x.absent ∨ y.absent))
    (hp : ¬ (x.present ∧ y.present)) : mkPair x y = .maybe (.pair x y) := by
  simp [mkPair, hn, hp]

/-- What holds of nothing, of the pair and of "the pair, or nothing" holds of `mkPair`. -/
theorem mkPair_cases (x y : Val D) (X : Val D → Prop) (hn : X .nothing) (hs : X (.pair x y))
    (hm : X (.maybe (.pair x y))) : X (mkPair x y) := by
  rcases Classical.em (x.absent ∨ y.absent) with h | h
  · rw [mkPair_none h]; exact hn
  · rcases Classical.em (x.present ∧ y.present) with h' | h'
    · rw [mkPair_some h'.1 h'.2]; exact hs
    · rw [mkPair_maybe h h']; exact hm

theorem mkBox_none {x : Val D} (h : x.absent) : mkBox x = .nothing := by
  simp [mkBox, h]

theorem mkBox_some {x : Val D} (hx : x.present) : mkBox x = .box x := by
  have hn : ¬ x.absent := fun h => not_present_of_absent h hx
  simp [mkBox, hn, hx]

theorem mkBox_maybe {x : Val D} (hn : ¬ x.absent) (hp : ¬ x.present) :
    mkBox x = .maybe (.box x) := by
  simp [mkBox, hn, hp]

theorem mkBox_cases (x : Val D) (X : Val D → Prop) (hn : X .nothing) (hs : X (.box x))
    (hm : X (.maybe (.box x))) : X (mkBox x) := by
  rcases Classical.em x.absent with h | h
  · rw [mkBox_none h]; exact hn
  · rcases Classical.em x.present with h' | h'
    · rw [mkBox_some h']; exact hs
    · rw [mkBox_maybe h h']; exact hm

/-! ## Fitting -/

/-- A pair fitted at the type `t`; `fa` and `fb` fit its sides [23.1]. -/
noncomputable def fitPair : Val D → (Val D → Val D) → (Val D → Val D) → Val D
  | .pair s t, fa, fb => mkPair (fa s) (fb t)
  | .alt s t, fa, fb => .alt (fitPair s fa fb) (fitPair t fa fb)
  | .maybe s, fa, fb => opt (fitPair s fa fb)
  | _, _, _ => .nothing

/-- A box fitted at the type `t`; `fa` fits what is inside [23.1]. -/
noncomputable def fitBox : Val D → (Val D → Val D) → Val D
  | .box s, fa => mkBox (fa s)
  | .alt s t, fa => .alt (fitBox s fa) (fitBox t fa)
  | .maybe s, fa => opt (fitBox s fa)
  | _, _ => .nothing

/-- The function `g` restricted to the function type `t`. Nothing when they take nothing in
common; the restricted function when they certainly take something; else that, or nothing
[23.4]. -/
noncomputable def mkCast (g t : Val D) : Val D :=
  open Classical in
  if (Val.cast g t).dom.absent then .nothing
  else if (Val.cast g t).dom.present then .cast g t
  else .maybe (.cast g t)

theorem mkCast_none {g t : Val D} (h : (Val.cast g t).dom.absent) : mkCast g t = .nothing := by
  unfold mkCast; rw [if_yes h]

theorem mkCast_some {g t : Val D} (h : (Val.cast g t).dom.present) : mkCast g t = .cast g t := by
  unfold mkCast; rw [if_no (fun hn => not_present_of_absent hn h), if_yes h]

theorem mkCast_maybe {g t : Val D} (hn : ¬ (Val.cast g t).dom.absent)
    (hp : ¬ (Val.cast g t).dom.present) : mkCast g t = .maybe (.cast g t) := by
  unfold mkCast; rw [if_no hn, if_no hp]

/-- What holds of nothing, of the restricted function and of "restricted, or nothing" holds of
`mkCast`. -/
theorem mkCast_cases (g t : Val D) (X : Val D → Prop) (hn : X .nothing) (hs : X (.cast g t))
    (hm : X (.maybe (.cast g t))) : X (mkCast g t) := by
  rcases Classical.em (Val.cast g t).dom.absent with h | h
  · rw [mkCast_none h]; exact hn
  · rcases Classical.em (Val.cast g t).dom.present with h' | h'
    · rw [mkCast_some h']; exact hs
    · rw [mkCast_maybe h h']; exact hm

/-- The function `g` fitted at the type `t`: restricted to each function type in `t` [23.1]. -/
noncomputable def fitFn (g : Val D) : Val D → Val D
  | .clo d e ρ => mkCast g (.clo d e ρ)
  | .cast f u => mkCast g (.cast f u)
  | .arrow a b => mkCast g (.arrow a b)
  | .some u => mkCast g (.some u)
  | .alt s t => .alt (fitFn g s) (fitFn g t)
  | .maybe s => opt (fitFn g s)
  | _ => .nothing

/-- `fit t v`: the part of the value `v` that fits the type `t` [23.1]. -/
noncomputable def fit : Val D → Val D → Val D
  | t, .data d k => fitData t d k
  | t, .pair a b => fitPair t (fun s => fit s a) (fun s => fit s b)
  | t, .box a => fitBox t (fun s => fit s a)
  | t, .alt a b => .alt (fit t a) (fit t b)
  | t, .maybe a => opt (fit t a)
  | t, .clo d e ρ => fitFn (.clo d e ρ) t
  | t, .cast g u => fitFn (.cast g u) t
  | t, .arrow a b => fitFn (.arrow a b) t
  | t, .some u => fitFn (.some u) t

/-- No pair type in `t` takes the pair; `la` and `lb` say a side is missed [23.2]. -/
def missPair : Val D → (Val D → Prop) → (Val D → Prop) → Prop
  | .pair s t, la, lb => la s ∨ lb t
  | .alt s t, la, lb => missPair s la lb ∧ missPair t la lb
  | _, _, _ => True

/-- [23.2] -/
def missBox : Val D → (Val D → Prop) → Prop
  | .box s, la => la s
  | .alt s t, la => missBox s la ∧ missBox t la
  | _, _ => True

/-- No function type in `t` takes a function [23.2]. -/
def missFn : Val D → Prop
  | .clo _ _ _ => False
  | .cast _ _ => False
  | .arrow _ _ => False
  | .some _ => False
  | .alt s t => missFn s ∧ missFn t
  | _ => True

/-- `miss t v`: some part of `v` is not taken by the type `t` [23.2]. -/
def miss : Val D → Val D → Prop
  | t, .data d _ => ¬ le d t.dpart
  | t, .pair a b => missPair t (fun s => miss s a) (fun s => miss s b)
  | t, .box a => missBox t (fun s => miss s a)
  | t, .alt a b => miss t a ∨ miss t b
  | t, .maybe a => miss t a
  | t, .clo _ _ _ => missFn t
  | t, .cast _ _ => missFn t
  | t, .arrow _ _ => missFn t
  | t, .some _ => missFn t

/-- Fitting `v` at `t` loses something: a part of `v` is not taken, or `t` is not known exactly
and `v` is something [23.3]. -/
def Lost (t v : Val D) : Prop := miss t v ∨ (¬ v.absent ∧ t.known = false)

/-! ## Something of a type -/

/-- `someOf t`: something of the type `t`, not known further. For data, some value within it;
for a function type, some function of that type; pairs, boxes and alternatives part by part
[23.5]. -/
noncomputable def someOf : Val D → Val D
  | .data d _ => .data d false
  | .pair a b => mkPair (someOf a) (someOf b)
  | .box a => mkBox (someOf a)
  | .alt a b => .alt (someOf a) (someOf b)
  | .maybe a => opt (someOf a)
  | .clo d e ρ => .some (.clo d e ρ)
  | .cast g t => .some (.cast g t)
  | .arrow a b => .some (.arrow a b)
  | .some t => .some (.some t)

/-- The functions in a value, and the function types in a type [23.6]. -/
def Val.fns : Val D → List (Val D)
  | .alt a b => a.fns ++ b.fns
  | .maybe a => a.fns
  | .clo d e ρ => [.clo d e ρ]
  | .cast g t => [.cast g t]
  | .arrow a b => [.arrow a b]
  | .some t => [.some t]
  | _ => []

/-- The pairs in a value, and the pair types in a type [23.6]. -/
def Val.pairs : Val D → List (Val D)
  | .alt a b => a.pairs ++ b.pairs
  | .maybe a => a.pairs
  | .pair a b => [.pair a b]
  | _ => []

/-- The boxes in a value, and the box types in a type [23.6]. -/
def Val.boxes : Val D → List (Val D)
  | .alt a b => a.boxes ++ b.boxes
  | .maybe a => a.boxes
  | .box a => [.box a]
  | _ => []

/-! ## Levels -/

theorem sh_cancel (k : Int) (d : D) : sh (-k) (sh k d) = d := by
  rw [sh_add, Int.add_right_neg, sh_zero]

theorem sh_cancel' (k : Int) (d : D) : sh k (sh (-k) d) = d := by
  rw [sh_add, Int.add_left_neg, sh_zero]

/-- An operation moved `k` levels: move the arguments back, operate, move the result [21.4]. -/
def Op.moved (k : Int) (o : Op D) : Op D where
  run := fun x y => sh k (o.run (sh (-k) x) (sh (-k) y))
  mono := fun h₁ h₂ => sh_mono k (o.mono (sh_mono (-k) h₁) (sh_mono (-k) h₂))

/-- A term moved `k` levels: every constant and every operation in it moved [22.10]. -/
def Term.shift (k : Int) : Term D → Term D
  | .var i => .var i
  | .const d => .const (sh k d)
  | .pair a b => .pair (a.shift k) (b.shift k)
  | .fst e => .fst (e.shift k)
  | .snd e => .snd (e.shift k)
  | .box e => .box (e.shift k)
  | .unbox e => .unbox (e.shift k)
  | .prim o a b => .prim (o.moved k) (a.shift k) (b.shift k)
  | .sum a b => .sum (a.shift k) (b.shift k)
  | .ascribe e T => .ascribe (e.shift k) (T.shift k)
  | .define v e => .define (v.shift k) (e.shift k)
  | .lam T e => .lam (T.shift k) (e.shift k)
  | .arrow a b => .arrow (a.shift k) (b.shift k)
  | .app f a => .app (f.shift k) (a.shift k)
  | .fold f a => .fold (f.shift k) (a.shift k)
  | .moved i e => .moved i (e.shift k)

/-- A value moved `k` levels [22.10]. -/
def shiftV (k : Int) : Val D → Val D
  | .data d m => .data (sh k d) m
  | .pair a b => .pair (shiftV k a) (shiftV k b)
  | .box a => .box (shiftV k a)
  | .alt a b => .alt (shiftV k a) (shiftV k b)
  | .maybe a => .maybe (shiftV k a)
  | .clo d e ρ => .clo (shiftV k d) (e.shift k) (shiftV k ρ)
  | .cast g t => .cast (shiftV k g) (shiftV k t)
  | .arrow a b => .arrow (shiftV k a) (shiftV k b)
  | .some t => .some (shiftV k t)

/-! ## The rules -/

mutual
  /-- `Eval e ρ r`: the term `e`, in the environment `ρ`, has the result `r`. -/
  inductive Eval : Term D → Val D → Val D → Prop
    /-- [24.1] -/
    | var (i : Nat) (ρ : Val D) : Eval (.var i) ρ (lookup ρ i)
    /-- [24.2] -/
    | const (d : D) (ρ : Val D) : Eval (.const d) ρ (.data d true)
    /-- [24.3] -/
    | pair {a b : Term D} {ρ x y : Val D} :
        Eval a ρ x → Eval b ρ y → Eval (.pair a b) ρ (mkPair x y)
    /-- [24.4] -/
    | fst {e : Term D} {ρ v : Val D} : Eval e ρ v → Eval (.fst e) ρ v.fst
    /-- [24.4] -/
    | snd {e : Term D} {ρ v : Val D} : Eval e ρ v → Eval (.snd e) ρ v.snd
    /-- [24.3] -/
    | box {e : Term D} {ρ v : Val D} : Eval e ρ v → Eval (.box e) ρ (mkBox v)
    /-- [24.4] -/
    | unbox {e : Term D} {ρ v : Val D} : Eval e ρ v → Eval (.unbox e) ρ v.unbox
    /-- [24.5] -/
    | prim {o : Op D} {a b : Term D} {ρ x y : Val D} :
        Eval a ρ x → Eval b ρ y → Eval (.prim o a b) ρ (primV o x y)
    /-- [24.6] -/
    | sum {a b : Term D} {ρ x y : Val D} :
        Eval a ρ x → Eval b ρ y → Eval (.sum a b) ρ (.alt x y)
    /-- [24.7] -/
    | ascribe {e T : Term D} {ρ v t : Val D} :
        Eval e ρ v → Eval T ρ t → Eval (.ascribe e T) ρ (fit t v)
    /-- [24.8] -/
    | define {v e : Term D} {ρ x r : Val D} :
        Eval v ρ x → Eval e (.pair x ρ) r → Eval (.define v e) ρ r
    /-- [24.9] -/
    | lam {T e : Term D} {ρ d : Val D} : Eval T ρ d → Eval (.lam T e) ρ (.clo d e ρ)
    /-- [24.10] -/
    | arrow {a b : Term D} {ρ x y : Val D} :
        Eval a ρ x → Eval b ρ y → Eval (.arrow a b) ρ (.arrow x y)
    /-- [24.11] -/
    | app {f a : Term D} {ρ fv av r : Val D} :
        Eval f ρ fv → Eval a ρ av → Apply fv av r → Eval (.app f a) ρ r
    /-- The function is asked about every piece of data, and about something within it; the
    fold is computed from the answers [24.12]. -/
    | fold {f a : Term D} {ρ fv av : Val D} {r s : D → Val D} :
        Eval f ρ fv → Eval a ρ av → (∀ x, Apply fv (.data x true) (r x)) →
        (∀ x, Apply fv (.data x false) (s x)) → Eval (.fold f a) ρ (foldV av r s)
    /-- [24.13] -/
    | moved {k : Int} {e : Term D} {ρ v : Val D} : Eval e ρ v → Eval (.moved k e) ρ (shiftV k v)
  /-- `Apply f a r`: `f a = r`. -/
  inductive Apply : Val D → Val D → Val D → Prop
    /-- A function runs on the part of the argument that fits its domain [24.14]. -/
    | fn {f a r : Val D} : f.isFun = true → Run f (fit f.dom a) r → Apply f a r
    /-- Alternatives: each is applied [24.15]. -/
    | alt {u v a x y : Val D} : Apply u a x → Apply v a y → Apply (.alt u v) a (.alt x y)
    /-- [24.15] -/
    | maybe {u a x : Val D} : Apply u a x → Apply (.maybe u) a (opt x)
    /-- Data is not a function [24.16]. -/
    | data {d : D} {k : Bool} {a : Val D} : Apply (.data d k) a (.data bot k)
    /-- A pair of functions is not a function [24.16]. -/
    | pair {u v a : Val D} : Apply (.pair u v) a .nothing
    /-- [24.16] -/
    | box {u a : Val D} : Apply (.box u) a .nothing
  /-- `Run f p r`: the function `f` on a parameter `p` that fits its domain. -/
  inductive Run : Val D → Val D → Val D → Prop
    /-- Given nothing: `!` [24.17]. -/
    | clo_none {d : Val D} {e : Term D} {ρ p : Val D} : p.absent → Run (.clo d e ρ) p .nothing
    /-- The body, with the parameter in front of the environment [24.18]. -/
    | clo {d : Val D} {e : Term D} {ρ p r : Val D} :
        p.present → Eval e (.pair p ρ) r → Run (.clo d e ρ) p r
    /-- A parameter that may be nothing: the body runs on it as something, and the result may
    be nothing [24.20]. -/
    | clo_maybe {d : Val D} {e : Term D} {ρ p r : Val D} :
        ¬ p.absent → ¬ p.present → Eval e (.pair p.sure ρ) r → Run (.clo d e ρ) p (opt r)
    /-- [24.17] -/
    | arrow_none {a b p : Val D} : p.absent → Run (.arrow a b) p .nothing
    /-- `A -> B` gives `B` whatever it is given [24.19]. -/
    | arrow {a b p : Val D} : p.present → Run (.arrow a b) p b
    /-- [24.20] -/
    | arrow_maybe {a b p : Val D} : ¬ p.absent → ¬ p.present → Run (.arrow a b) p (opt b)
    /-- A restricted function: apply it, ask the type for the type of the result, fit [24.21]. -/
    | cast {g t p r s : Val D} : Apply g p r → Res t p s → Run (.cast g t) p (fit s r)
    /-- Some function of the type `t`, given nothing: `!` [24.17]. -/
    | some_none {t p : Val D} : p.absent → Run (.some t) p .nothing
    /-- Some function of the type `t` gives something of the type `t` gives, or nothing
    [24.24]. -/
    | some {t p s : Val D} : ¬ p.absent → Res t p s → Run (.some t) p (opt (someOf s))
    /-- [24.22] -/
    | other {t p : Val D} : t.isFun = false → Run t p .nothing
  /-- `Res t p s`: the function type `t` gives results of type `s` for the parameter `p`. -/
  inductive Res : Val D → Val D → Val D → Prop
    /-- `A -> B` gives `B`, also for a parameter that may be nothing [24.23]. -/
    | arrow {a b p : Val D} : Res (.arrow a b) p b
    /-- [24.23] -/
    | other {t p s : Val D} : t.isArrow = false → Run t p s → Res t p s
end

/-! ## A type error: the run drops something -/

/-- Taking a side of `v` loses a part of it: a part that is something and not a pair [25.2]. -/
def Val.lostPair : Val D → Prop
  | .data d _ => d ≠ bot
  | .pair _ _ => False
  | .alt a b => a.lostPair ∨ b.lostPair
  | .maybe a => a.lostPair
  | _ => True

/-- Opening `v` loses a part of it: a part that is something and not a box [25.2]. -/
def Val.lostBox : Val D → Prop
  | .data d _ => d ≠ bot
  | .box _ => False
  | .alt a b => a.lostBox ∨ b.lostBox
  | .maybe a => a.lostBox
  | _ => True

/-- An operation on data loses a part of `v`: a part that is not data [25.3]. -/
def Val.lostData : Val D → Prop
  | .data _ _ => False
  | .alt a b => a.lostData ∨ b.lostData
  | .maybe a => a.lostData
  | _ => True

/-- Applying `v` loses the argument: a part of `v` is something and not a function [25.6]. -/
def Val.lostFun : Val D → Prop
  | .data d _ => d ≠ bot
  | .clo _ _ _ => False
  | .cast _ _ => False
  | .arrow _ _ => False
  | .some _ => False
  | .alt a b => a.lostFun ∨ b.lostFun
  | .maybe a => a.lostFun
  | _ => True

/-- The parts of a term that are run in the same environment as the term [25.1]. -/
def Term.parts : Term D → List (Term D)
  | .var _ => []
  | .const _ => []
  | .pair a b => [a, b]
  | .fst e => [e]
  | .snd e => [e]
  | .box e => [e]
  | .unbox e => [e]
  | .prim _ a b => [a, b]
  | .sum a b => [a, b]
  | .ascribe e T => [e, T]
  | .define v _ => [v]
  | .lam T _ => [T]
  | .arrow a b => [a, b]
  | .app f a => [f, a]
  | .fold f a => [f, a]
  | .moved _ e => [e]

mutual
  /-- `Drops e ρ`: the run of `e` in the environment `ρ` drops something. This is a type
  error. -/
  inductive Drops : Term D → Val D → Prop
    /-- A part of the term drops something [25.1]. -/
    | part {e e' : Term D} {ρ : Val D} : e' ∈ e.parts → Drops e' ρ → Drops e ρ
    /-- [25.2] -/
    | fst {e : Term D} {ρ v : Val D} : Eval e ρ v → v.lostPair → Drops (.fst e) ρ
    /-- [25.2] -/
    | snd {e : Term D} {ρ v : Val D} : Eval e ρ v → v.lostPair → Drops (.snd e) ρ
    /-- [25.2] -/
    | unbox {e : Term D} {ρ v : Val D} : Eval e ρ v → v.lostBox → Drops (.unbox e) ρ
    /-- [25.3] -/
    | prim_left {o : Op D} {a b : Term D} {ρ x : Val D} :
        Eval a ρ x → x.lostData → Drops (.prim o a b) ρ
    /-- [25.3] -/
    | prim_right {o : Op D} {a b : Term D} {ρ y : Val D} :
        Eval b ρ y → y.lostData → Drops (.prim o a b) ρ
    /-- The value does not fit the type it is ascribed [25.4]. -/
    | ascribe {e T : Term D} {ρ v t : Val D} :
        Eval e ρ v → Eval T ρ t → Unfit t v → Drops (.ascribe e T) ρ
    /-- [25.5] -/
    | define {v e : Term D} {ρ x : Val D} :
        Eval v ρ x → Drops e (.pair x ρ) → Drops (.define v e) ρ
    /-- Something that is not a function is applied [25.6]. -/
    | app_fun {f a : Term D} {ρ fv av : Val D} :
        Eval f ρ fv → Eval a ρ av → fv.lostFun → ¬ av.absent → Drops (.app f a) ρ
    /-- The argument does not fit the domain. Alternatives of functions take what any of them
    takes. Applying nothing drops nothing, so a function that may be nothing is asked as the
    function it may be [25.7]. -/
    | app_arg {f a : Term D} {ρ fv av : Val D} :
        Eval f ρ fv → Eval a ρ av → ¬ fv.absent → Unfit fv.sure.dom av → Drops (.app f a) ρ
    /-- [25.8] -/
    | app_run {f a : Term D} {ρ fv av : Val D} :
        Eval f ρ fv → Eval a ρ av → DropsApply fv av → Drops (.app f a) ρ
    /-- Something that is not data is folded [25.12]. -/
    | fold_value {f a : Term D} {ρ av : Val D} :
        Eval a ρ av → av.lostData → Drops (.fold f a) ρ
    /-- [25.12] -/
    | fold_fun {f a : Term D} {ρ fv av : Val D} :
        Eval f ρ fv → Eval a ρ av → fv.lostFun → ¬ av.absent → Drops (.fold f a) ρ
    /-- What the function is given during the fold does not fit its domain [25.13]. -/
    | fold_needs {f a : Term D} {ρ fv av : Val D} {r : D → Val D} :
        Eval f ρ fv → Eval a ρ av → (∀ x, Apply fv (.data x true) (r x)) → ¬ fv.absent →
        Lost fv.sure.dom (needsV av r) → Drops (.fold f a) ρ
    /-- The function drops something on data of its own domain [25.14]. -/
    | fold_handler {f a : Term D} {ρ fv : Val D} {x : D} :
        Eval f ρ fv → le x fv.dom.dpart → DropsApply fv (.data x true) → Drops (.fold f a) ρ
    /-- The function gives something that is not data [25.14]. -/
    | fold_result {f a : Term D} {ρ fv r : Val D} {x : D} :
        Eval f ρ fv → le x fv.dom.dpart → Apply fv (.data x true) r → r.lostData →
        Drops (.fold f a) ρ
  /-- `DropsApply f a`: something is dropped while `f` is applied to `a`. -/
  inductive DropsApply : Val D → Val D → Prop
    /-- [25.8] -/
    | fn {f a : Val D} : f.isFun = true → DropsRun f (fit f.dom a) → DropsApply f a
    /-- [25.8] -/
    | alt_left {u v a : Val D} : DropsApply u a → DropsApply (.alt u v) a
    /-- [25.8] -/
    | alt_right {u v a : Val D} : DropsApply v a → DropsApply (.alt u v) a
    /-- [25.8] -/
    | maybe {u a : Val D} : DropsApply u a → DropsApply (.maybe u) a
  /-- `DropsRun f p`: the function `f` on the parameter `p` drops something. -/
  inductive DropsRun : Val D → Val D → Prop
    /-- [25.9] -/
    | clo {d : Val D} {e : Term D} {ρ p : Val D} :
        ¬ p.absent → Drops e (.pair p.sure ρ) → DropsRun (.clo d e ρ) p
    /-- The restricted function does not take all that its type lets through [25.10]. -/
    | cast_arg {g t p : Val D} : ¬ g.absent → Unfit g.sure.dom p → DropsRun (.cast g t) p
    /-- [25.10] -/
    | cast_fun {g t p : Val D} : DropsApply g p → DropsRun (.cast g t) p
    /-- [25.10] -/
    | cast_type {g t p : Val D} : t.isArrow = false → DropsRun t p → DropsRun (.cast g t) p
    /-- The result does not fit the result type [25.11]. -/
    | cast_result {g t p r s : Val D} :
        Apply g p r → Res t p s → Unfit s r → DropsRun (.cast g t) p
    /-- The type of some function drops something as a function [25.10]. -/
    | some_type {t p : Val D} : t.isArrow = false → DropsRun t p → DropsRun (.some t) p
  /-- `Unfit t v`: the value `v` does not fit the type `t`. -/
  inductive Unfit : Val D → Val D → Prop
    /-- Fitting loses something of the value [23.3]. -/
    | lost {t v : Val D} : Lost t v → Unfit t v
    /-- A pair in the value fits no pair type in `t` [23.7]. -/
    | pair {t v a b : Val D} : .pair a b ∈ v.pairs → (∀ s, s ∈ t.pairs → UnfitPair s a b) →
        Unfit t v
    /-- A box in the value fits no box type in `t` [23.7]. -/
    | box {t v a : Val D} : .box a ∈ v.boxes → (∀ s, s ∈ t.boxes → UnfitBox s a) → Unfit t v
    /-- The functions in the value fit no function type in `t` [23.7]. -/
    | fn {t v : Val D} : v.fns ≠ [] → (∀ f, f ∈ t.fns → UnfitFn f v) → Unfit t v
  /-- `UnfitPair s a b`: the pair of `a` and `b` does not fit the pair type `s`: a side does
  not fit [23.7]. -/
  inductive UnfitPair : Val D → Val D → Val D → Prop
    | fst {s₁ s₂ a b : Val D} : Unfit s₁ a → UnfitPair (.pair s₁ s₂) a b
    | snd {s₁ s₂ a b : Val D} : Unfit s₂ b → UnfitPair (.pair s₁ s₂) a b
  /-- `UnfitBox s a`: the box around `a` does not fit the box type `s` [23.7]. -/
  inductive UnfitBox : Val D → Val D → Prop
    | box {s a : Val D} : Unfit s a → UnfitBox (.box s) a
  /-- `UnfitFn f v`: the functions in `v` do not fit the function type `f`. Restricted to `f`
  and given something `f` takes, they do not take it, or drop something, or give what the type
  `f` gives for it does not take. This is settled where the functions are fitted [23.8]. -/
  inductive UnfitFn : Val D → Val D → Prop
    /-- Together they do not take all that `f` takes. Alternatives of functions take what any
    of them takes. -/
    | takes {f v : Val D} : Unfit v.sure.dom (someOf f.dom) → UnfitFn f v
    /-- One of them drops something. -/
    | inside {f v g : Val D} : g ∈ v.fns → DropsApply g (someOf f.dom) → UnfitFn f v
    /-- The type drops something as a function. -/
    | type {f v : Val D} : f.isArrow = false → DropsRun f (someOf f.dom) → UnfitFn f v
    /-- The result of one of them does not fit the type of the result. Where that type is not
    known before the function is called, because it depends on the argument, this is settled
    at the call [25.11]. -/
    | gives {f v g r s : Val D} : g ∈ v.fns → Apply g (someOf f.dom) r →
        Res f (someOf f.dom) s → s.known = true → Unfit s r → UnfitFn f v
end

/-! ## Two runs -/

theorem not_drops_const (d : D) (ρ : Val D) : ¬ Drops (.const d) ρ := by
  intro h
  cases h with
  | part hm _ => simp [Term.parts] at hm

theorem not_drops_var (i : Nat) (ρ : Val D) : ¬ Drops (.var i) ρ := by
  intro h
  cases h with
  | part hm _ => simp [Term.parts] at hm

/-- Data does not fit a type only when fitting it loses something. -/
theorem unfit_data {t : Val D} {d : D} {k : Bool} (h : Unfit t (.data d k)) :
    Lost t (.data d k) := by
  cases h with
  | lost hl => exact hl
  | pair hm _ => simp [Val.pairs] at hm
  | box hm _ => simp [Val.boxes] at hm
  | fn hn _ => simp [Val.fns] at hn

/-- Data given to a function that wants other data is dropped: `3` for a `Str` [25.15]. -/
theorem wrong_data_drops {T d : D} (h : ¬ le d T) (body : Term D) (ρ : Val D) :
    Drops (.app (.lam (.const T) body) (.const d)) ρ :=
  Drops.app_arg (Eval.lam (Eval.const T ρ)) (Eval.const d ρ) (fun hn => hn)
    (Unfit.lost (Or.inl h))

theorem inf_self (a : D) : inf a a = a :=
  le_antisymm (inf_le_left a a) (le_inf (le_refl a) (le_refl a))

/-- A function that takes less than a function type asks is dropped where it is given:
`(x :: Int) => x` for a `Num -> Num` [25.15]. -/
theorem narrow_function_drops {A B T : D} (h : ¬ le A T) (body e : Term D) (ρ : Val D) :
    Drops (.app (.lam (.arrow (.const A) (.const B)) e) (.lam (.const T) body)) ρ :=
  Drops.app_arg (Eval.lam (Eval.arrow (Eval.const A ρ) (Eval.const B ρ)))
    (Eval.lam (Eval.const T ρ)) (fun hn => hn)
    (Unfit.fn (by simp [Val.fns]) fun f hf => by
      simp only [Val.sure, Val.dom, Val.fns, List.mem_singleton] at hf
      subst hf
      exact UnfitFn.takes (Unfit.lost (Or.inl h)))

/-- A function whose result is not of the type a function type gives is dropped where it is
given, before it is called: `(x :: Num) => "a"` for a `Num -> Num` [25.15]. -/
theorem wrong_result_drops {A B c : D} (hA : A ≠ bot) (h : ¬ le c B) (e : Term D) (ρ : Val D) :
    Drops (.app (.lam (.arrow (.const A) (.const B)) e) (.lam (.const A) (.const c))) ρ := by
  have hfit : fit (.data A true) (.data A false : Val D) = .data (inf A A) false :=
    fitData_some (by simp) ⟨rfl, le_refl A⟩
  have happly : Apply (.clo (.data A true) (.const c) ρ) (.data A false) (.data c true) :=
    Apply.fn rfl (by
      show Run _ (fit (.data A true) (.data A false)) _
      rw [hfit]
      exact Run.clo (by rw [inf_self]; exact hA) (Eval.const c _))
  refine Drops.app_arg (Eval.lam (Eval.arrow (Eval.const A ρ) (Eval.const B ρ)))
    (Eval.lam (Eval.const A ρ)) (fun hn => hn) (Unfit.fn (by simp [Val.fns]) fun f hf => ?_)
  simp only [Val.sure, Val.dom, Val.fns, List.mem_singleton] at hf
  subst hf
  exact UnfitFn.gives (List.mem_singleton.mpr rfl) happly Res.arrow rfl (Unfit.lost (Or.inl h))

/-- The identity on a type, given data of that type, drops nothing [25.15]. -/
theorem identity_keeps {T d : D} (hle : le d T) (ρ : Val D) :
    ¬ Drops (.app (.lam (.const T) (.var 0)) (.const d)) ρ := by
  intro h
  cases h with
  | part hm h₁ =>
    simp only [Term.parts, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl
    · cases h₁ with
      | part hm' h₂ =>
        simp only [Term.parts, List.mem_cons, List.mem_nil_iff, or_false] at hm'
        subst hm'
        exact not_drops_const _ _ h₂
    · exact not_drops_const _ _ h₁
  | app_fun hf _ hl _ =>
    cases hf with
    | lam hd => exact hl
  | app_arg hf ha _ hl =>
    cases hf with
    | lam hd =>
      cases hd
      cases ha
      rcases unfit_data hl with hl | ⟨_, hl⟩
      · exact hl hle
      · simp [Val.sure, Val.dom, Val.known] at hl
  | app_run hf ha h₃ =>
    cases hf with
    | lam hd =>
      cases hd
      cases ha
      cases h₃ with
      | fn _ hr =>
        cases hr with
        | clo _ hb => exact not_drops_var _ _ hb

end Nagelfluh.Evaluator
