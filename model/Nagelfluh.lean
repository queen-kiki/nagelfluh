/-!
# The nagelfluh algebra: a set model

A term means a set of flat tuples of atoms. This file defines that meaning and proves the laws
of the algebra in it. A law proven here holds in a model, so the laws proven here cannot
contradict each other.

| section | |
|---|---|
| 1 to 3 | terms, the semiring of tuples and sums, within |
| 4 | levels, `lift`, `::` |
| 5 | boxes and labels |
| 6 | types too large to list, universes |
| 7 | projection |
| 8 | functions as values: a function is the sum of its steps |
| 9 | tuples of functions, applied side by side |
| 10 | `dom` and `cod`, and whether an argument fits |
| 11 | the arrow and the dependent arrow |
| 12 | functions that are generic over levels |
| 13 | the whole language: the law, application, `lift` through any term, checking a program with givens |

A given is a free variable of a term; `Term.check` is the statement about them.

The model has values only. It does not say which results are reported: a misfit shows as `!`,
and `!` has every type. `Term.beta_fits`, `Term.beta_none` and `fits_of_type` say what happens
when an argument fits a written domain entirely or not at all; turning that into errors and
warnings is left to the implementation.

Not in here: a level as a value that a function takes (`n => Univ n`), and a notation for
tuples whose members differ by index.
-/

namespace Nagelfluh

universe u
variable {α : Type u}

/-! ## 1. Terms -/

/-- An atom: a base atom with a level, a box around a flat tuple, or one step of a function:
"given all of these tuples, this tuple is among the answers". A function is the sum of its
steps. -/
inductive Letter (α : Type u) : Type u where
  | lit : α → Nat → Letter α
  | box : List (Letter α) → Letter α
  | arr : List (List (Letter α)) → List (Letter α) → Letter α

/-- A flat tuple. -/
abbrev Word (α : Type u) := List (Letter α)

/-- What a term means: the set of its alternatives. -/
def Lang (α : Type u) := Word α → Prop

@[ext] theorem Lang.ext {a b : Lang α} (h : ∀ w, a w ↔ b w) : a = b :=
  funext fun w => propext (h w)

/-- `!` -/
def zero : Lang α := fun _ => False
/-- `()` -/
def one : Lang α := fun w => w = []
/-- `a | b` -/
def sum (a b : Lang α) : Lang α := fun w => a w ∨ b w
/-- `a, b` -/
def tup (a b : Lang α) : Lang α := fun w => ∃ u v, a u ∧ b v ∧ w = u ++ v
/-- One alternative. -/
def single (w : Word α) : Lang α := fun v => v = w
/-- `a` is within `b`. -/
def within (a b : Lang α) : Prop := ∀ w, a w → b w

/-! ## 2. The semiring -/

theorem tup_assoc (a b c : Lang α) : tup (tup a b) c = tup a (tup b c) := by
  ext w; constructor
  · rintro ⟨_, x, ⟨u, v, hu, hv, rfl⟩, hx, rfl⟩
    exact ⟨u, v ++ x, hu, ⟨v, x, hv, hx, rfl⟩, by simp⟩
  · rintro ⟨u, _, hu, ⟨v, x, hv, hx, rfl⟩, rfl⟩
    exact ⟨u ++ v, x, ⟨u, v, hu, hv, rfl⟩, hx, by simp⟩

theorem tup_one (a : Lang α) : tup a one = a := by
  ext w; constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    cases hv; simpa using hu
  · intro h; exact ⟨w, [], h, rfl, by simp⟩

theorem one_tup (a : Lang α) : tup one a = a := by
  ext w; constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    cases hu; simpa using hv
  · intro h; exact ⟨[], w, rfl, h, by simp⟩

theorem sum_assoc (a b c : Lang α) : sum (sum a b) c = sum a (sum b c) := by
  ext w; simp only [sum]; exact or_assoc

theorem sum_comm (a b : Lang α) : sum a b = sum b a := by
  ext w; simp only [sum]; exact or_comm

theorem sum_zero (a : Lang α) : sum a zero = a := by
  ext w; simp [sum, zero]

theorem sum_idem (a : Lang α) : sum a a = a := by
  ext w; simp [sum]

theorem tup_sum (a b c : Lang α) : tup a (sum b c) = sum (tup a b) (tup a c) := by
  ext w; constructor
  · rintro ⟨u, v, hu, hv | hv, rfl⟩
    · exact Or.inl ⟨u, v, hu, hv, rfl⟩
    · exact Or.inr ⟨u, v, hu, hv, rfl⟩
  · rintro (⟨u, v, hu, hv, rfl⟩ | ⟨u, v, hu, hv, rfl⟩)
    · exact ⟨u, v, hu, Or.inl hv, rfl⟩
    · exact ⟨u, v, hu, Or.inr hv, rfl⟩

theorem sum_tup (a b c : Lang α) : tup (sum a b) c = sum (tup a c) (tup b c) := by
  ext w; constructor
  · rintro ⟨u, v, hu | hu, hv, rfl⟩
    · exact Or.inl ⟨u, v, hu, hv, rfl⟩
    · exact Or.inr ⟨u, v, hu, hv, rfl⟩
  · rintro (⟨u, v, hu, hv, rfl⟩ | ⟨u, v, hu, hv, rfl⟩)
    · exact ⟨u, v, Or.inl hu, hv, rfl⟩
    · exact ⟨u, v, Or.inr hu, hv, rfl⟩

theorem tup_zero (a : Lang α) : tup a zero = zero := by
  ext w; constructor
  · rintro ⟨u, v, _, hv, _⟩; exact hv
  · intro h; exact h.elim

theorem zero_tup (a : Lang α) : tup zero a = zero := by
  ext w; constructor
  · rintro ⟨u, v, hu, _, _⟩; exact hu
  · intro h; exact h.elim

/-! ## 3. Within -/

/-- Within is not a primitive: it is `a | b = b`. -/
theorem within_iff_sum (a b : Lang α) : within a b ↔ sum a b = b := by
  constructor
  · intro h; ext w; constructor
    · rintro (ha | hb)
      · exact h w ha
      · exact hb
    · exact Or.inr
  · intro h w ha; rw [← h]; exact Or.inl ha

theorem within_refl (a : Lang α) : within a a := fun _ h => h

theorem within_trans {a b c : Lang α} (h₁ : within a b) (h₂ : within b c) : within a c :=
  fun w h => h₂ w (h₁ w h)

theorem within_antisymm {a b : Lang α} (h₁ : within a b) (h₂ : within b a) : a = b := by
  ext w; exact ⟨h₁ w, h₂ w⟩

theorem zero_within (a : Lang α) : within zero a := fun _ h => h.elim

theorem within_sum_left (a b : Lang α) : within a (sum a b) := fun _ h => Or.inl h

theorem within_sum_right (a b : Lang α) : within b (sum a b) := fun _ h => Or.inr h

/-- A sum is within `c` exactly when each side is. -/
theorem sum_within {a b c : Lang α} : within (sum a b) c ↔ within a c ∧ within b c := by
  constructor
  · intro h; exact ⟨fun w ha => h w (Or.inl ha), fun w hb => h w (Or.inr hb)⟩
  · rintro ⟨h₁, h₂⟩ w (ha | hb)
    · exact h₁ w ha
    · exact h₂ w hb

/-- A tuple is within a tuple position by position. -/
theorem tup_within {a b A B : Lang α} (ha : within a A) (hb : within b B) :
    within (tup a b) (tup A B) := by
  rintro w ⟨u, v, hu, hv, rfl⟩
  exact ⟨u, v, ha u hu, hb v hv, rfl⟩

theorem sum_mono {a b A B : Lang α} (ha : within a A) (hb : within b B) :
    within (sum a b) (sum A B) := by
  rintro w (h | h)
  · exact Or.inl (ha w h)
  · exact Or.inr (hb w h)

/-! ## 4. Levels and lift -/

/-- One level up, in every position. -/
def Letter.lift : Letter α → Letter α
  | .lit a n => .lit a (n + 1)
  | .box w => .box (w.map Letter.lift)
  | .arr β b => .arr (β.map (fun w => w.map Letter.lift)) (b.map Letter.lift)
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ b›; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ β›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)

/-- One level down; used only to show that `lift` loses nothing. -/
def Letter.lower : Letter α → Letter α
  | .lit a n => .lit a (n - 1)
  | .box w => .box (w.map Letter.lower)
  | .arr β b => .arr (β.map (fun w => w.map Letter.lower)) (b.map Letter.lower)
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ b›; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ β›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)

theorem map_lower_lift (w : Word α) (h : ∀ x ∈ w, x.lift.lower = x) :
    (w.map Letter.lift).map Letter.lower = w := by
  rw [List.map_map]
  calc w.map (Letter.lower ∘ Letter.lift) = w.map id :=
        List.map_congr_left (fun x hx => h x hx)
    _ = w := List.map_id w

theorem Letter.lower_lift : ∀ l : Letter α, l.lift.lower = l
  | .lit a n => by simp [Letter.lift, Letter.lower]
  | .box w => by
    have h : ∀ x ∈ w, x.lift.lower = x := fun x _ => Letter.lower_lift x
    simp only [Letter.lift, Letter.lower]
    rw [map_lower_lift w h]
  | .arr β b => by
    have hb : ∀ x ∈ b, x.lift.lower = x := fun x _ => Letter.lower_lift x
    have hβ : ∀ w ∈ β, ∀ x ∈ w, x.lift.lower = x := fun w _ x _ => Letter.lower_lift x
    simp only [Letter.lift, Letter.lower]
    rw [map_lower_lift b hb, List.map_map]
    congr 1
    calc β.map ((fun w => w.map Letter.lower) ∘ (fun w => w.map Letter.lift)) = β.map id :=
          List.map_congr_left (fun w hw => map_lower_lift w (hβ w hw))
      _ = β := List.map_id β
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ b›; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ β›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)

/-- Whether every base atom in it sits on level `n`. -/
def Letter.isLevel (n : Nat) : Letter α → Bool
  | .lit _ m => m == n
  | .box w => w.all (fun l => l.isLevel n)
  | .arr β b => β.all (fun w => w.all (fun l => l.isLevel n)) && b.all (fun l => l.isLevel n)
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ b›; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ β›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)

theorem all_lift (n : Nat) (w : Word α) (h : ∀ x ∈ w, x.lift.isLevel (n + 1) = x.isLevel n) :
    (w.map Letter.lift).all (fun l => l.isLevel (n + 1)) = w.all (fun l => l.isLevel n) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.map_cons, List.all_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem all_lift2 (n : Nat) (β : List (Word α))
    (h : ∀ w ∈ β, ∀ x ∈ w, x.lift.isLevel (n + 1) = x.isLevel n) :
    (β.map (fun w => w.map Letter.lift)).all (fun w => w.all (fun l => l.isLevel (n + 1)))
      = β.all (fun w => w.all (fun l => l.isLevel n)) := by
  induction β with
  | nil => rfl
  | cons w β ih =>
    simp only [List.map_cons, List.all_cons]
    rw [all_lift n w (h w (by simp)), ih (fun v hv => h v (by simp [hv]))]

/-- `lift` raises the level by one. -/
theorem Letter.isLevel_lift (n : Nat) : ∀ l : Letter α, l.lift.isLevel (n + 1) = l.isLevel n
  | .lit a m => by simp [Letter.lift, Letter.isLevel]
  | .box w => by
    have h : ∀ x ∈ w, x.lift.isLevel (n + 1) = x.isLevel n :=
      fun x _ => Letter.isLevel_lift n x
    simp only [Letter.lift, Letter.isLevel]
    exact all_lift n w h
  | .arr β b => by
    have hb : ∀ x ∈ b, x.lift.isLevel (n + 1) = x.isLevel n :=
      fun x _ => Letter.isLevel_lift n x
    have hβ : ∀ w ∈ β, ∀ x ∈ w, x.lift.isLevel (n + 1) = x.isLevel n :=
      fun w _ x _ => Letter.isLevel_lift n x
    simp only [Letter.lift, Letter.isLevel]
    rw [all_lift n b hb, all_lift2 n β hβ]
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ b›; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ β›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)

/-- `lift` on a flat tuple. -/
def liftW (w : Word α) : Word α := w.map Letter.lift

theorem liftW_append (u v : Word α) : liftW (u ++ v) = liftW u ++ liftW v := by
  simp [liftW]

theorem liftW_inj {u v : Word α} (h : liftW u = liftW v) : u = v := by
  have h' := congrArg (List.map Letter.lower) h
  simp only [liftW, List.map_map] at h'
  have e : ∀ w : Word α, w.map (Letter.lower ∘ Letter.lift) = w := fun w => by
    calc w.map (Letter.lower ∘ Letter.lift) = w.map id :=
          List.map_congr_left (fun x _ => Letter.lower_lift x)
      _ = w := List.map_id w
  rw [e u, e v] at h'
  exact h'

/-- `lift a` -/
def Lift (a : Lang α) : Lang α := fun w => ∃ u, a u ∧ w = liftW u

theorem Lift_liftW {a : Lang α} {w : Word α} : Lift a (liftW w) ↔ a w := by
  constructor
  · rintro ⟨u, hu, h⟩
    have := liftW_inj h
    subst this; exact hu
  · intro h; exact ⟨w, h, rfl⟩

theorem Lift_sum (a b : Lang α) : Lift (sum a b) = sum (Lift a) (Lift b) := by
  ext w; constructor
  · rintro ⟨u, hu | hu, rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨u, hu, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨u, Or.inl hu, rfl⟩
    · exact ⟨u, Or.inr hu, rfl⟩

theorem Lift_tup (a b : Lang α) : Lift (tup a b) = tup (Lift a) (Lift b) := by
  ext w; constructor
  · rintro ⟨_, ⟨u, v, hu, hv, rfl⟩, rfl⟩
    exact ⟨liftW u, liftW v, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, liftW_append u v⟩
  · rintro ⟨_, _, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u ++ v, ⟨u, v, hu, hv, rfl⟩, (liftW_append u v).symm⟩

theorem Lift_one : Lift (one : Lang α) = one := by
  ext w; constructor
  · rintro ⟨u, hu, rfl⟩; cases hu; rfl
  · intro h; cases h; exact ⟨[], rfl, rfl⟩

theorem Lift_zero : Lift (zero : Lang α) = zero := by
  ext w; constructor
  · rintro ⟨u, hu, _⟩; exact hu
  · intro h; exact h.elim

/-- `lift` keeps the order, both ways. -/
theorem Lift_within {a b : Lang α} : within (Lift a) (Lift b) ↔ within a b := by
  constructor
  · intro h w hw
    exact Lift_liftW.mp (h (liftW w) ⟨w, hw, rfl⟩)
  · rintro h _ ⟨u, hu, rfl⟩
    exact ⟨u, h u hu, rfl⟩

/-- `e :: T`: lift the left side, then within. -/
def ofType (e T : Lang α) : Prop := within (Lift e) T

/-- Typing goes through a tuple position by position. -/
theorem ofType_tup {a b A B : Lang α} (ha : ofType a A) (hb : ofType b B) :
    ofType (tup a b) (tup A B) := by
  unfold ofType; rw [Lift_tup]; exact tup_within ha hb

/-- A sum has a type exactly when each alternative has it. -/
theorem ofType_sum {a b T : Lang α} : ofType (sum a b) T ↔ ofType a T ∧ ofType b T := by
  unfold ofType; rw [Lift_sum]; exact sum_within

/-- `() :: ()`: the empty tuple needs no level. -/
theorem ofType_one : ofType (one : Lang α) one := by
  unfold ofType; rw [Lift_one]; exact within_refl _

/-- `!` has every type. -/
theorem ofType_zero (T : Lang α) : ofType zero T := by
  unfold ofType; rw [Lift_zero]; exact zero_within _

/-- `x :: lift A` says the same as `x within A`. -/
theorem ofType_Lift {x A : Lang α} : ofType x (Lift A) ↔ within x A := Lift_within

/-- A wider type still fits. -/
theorem ofType_mono {e T T' : Lang α} (h : ofType e T) (hT : within T T') : ofType e T' :=
  within_trans h hT

/-- A smaller term still fits. -/
theorem ofType_anti {e e' T : Lang α} (h : ofType e T) (he : within e' e) : ofType e' T :=
  within_trans (Lift_within.mpr he) h

/-! ## 5. Boxes and labels -/

/-- `{a}`: one atom whatever `a` is. -/
def box (a : Lang α) : Lang α := fun w => ∃ u, a u ∧ w = [Letter.box u]

/-- A box passes sums through. -/
theorem box_sum (a b : Lang α) : box (sum a b) = sum (box a) (box b) := by
  ext w; constructor
  · rintro ⟨u, hu | hu, rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨u, hu, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨u, Or.inl hu, rfl⟩
    · exact ⟨u, Or.inr hu, rfl⟩

theorem box_zero : box (zero : Lang α) = zero := by
  ext w; constructor
  · rintro ⟨u, hu, _⟩; exact hu
  · intro h; exact h.elim

theorem liftW_box (u : Word α) : liftW [Letter.box u] = [Letter.box (liftW u)] := by
  simp [liftW, Letter.lift]

theorem Lift_box (a : Lang α) : Lift (box a) = box (Lift a) := by
  ext w; constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨liftW u, ⟨u, hu, rfl⟩, liftW_box u⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨[Letter.box u], ⟨u, hu, rfl⟩, (liftW_box u).symm⟩

theorem box_within {a b : Lang α} : within (box a) (box b) ↔ within a b := by
  constructor
  · intro h w hw
    obtain ⟨u, hu, e⟩ := h [Letter.box w] ⟨w, hw, rfl⟩
    cases e; exact hu
  · rintro h _ ⟨u, hu, rfl⟩
    exact ⟨u, h u hu, rfl⟩

theorem ofType_box {a A : Lang α} : ofType (box a) (box A) ↔ ofType a A := by
  unfold ofType; rw [Lift_box]; exact box_within

/-- A base atom at a level: a number, a text, a label. -/
def atom (x : α) (n : Nat) : Lang α := single [Letter.lit x n]

theorem Lift_atom (x : α) (n : Nat) : Lift (atom x n) = atom x (n + 1) := by
  ext w; constructor
  · rintro ⟨u, hu, rfl⟩; cases hu; simp [atom, single, liftW, Letter.lift]
  · intro h; cases h; exact ⟨[Letter.lit x n], rfl, by simp [liftW, Letter.lift]⟩

/-- The type of a label is that label, one level up. -/
theorem atom_ofType (x : α) (n : Nat) : ofType (atom x n) (atom x (n + 1)) := by
  unfold ofType; rw [Lift_atom]; exact within_refl _

/-- A label is not its own type. -/
theorem atom_not_ofType_self (x : α) (n : Nat) : ¬ ofType (atom x n) (atom x n) := by
  unfold ofType; rw [Lift_atom]
  intro h
  have := h [Letter.lit x (n + 1)] rfl
  simp [atom, single] at this

/-- `l: e`, written for `{l, e}`. The label has a level of its own. -/
def field (l : α) (n : Nat) (e : Lang α) : Lang α := box (tup (atom l n) e)

/-- `l: e :: l: T` is the tuple rule inside a box, with the label one level up. -/
theorem field_ofType {e T : Lang α} (l : α) (n : Nat) (h : ofType e T) :
    ofType (field l n e) (field l (n + 1) T) :=
  ofType_box.mpr (ofType_tup (atom_ofType l n) h)

theorem field_sum (l : α) (n : Nat) (a b : Lang α) :
    field l n (sum a b) = sum (field l n a) (field l n b) := by
  unfold field; rw [tup_sum, box_sum]

/-! ## 6. Types too large to list, and universes -/

/-- Every base atom that passes `P`, as one type above level `n`. `Num` is one of these. -/
def big (P : α → Prop) (n : Nat) : Lang α := fun w => ∃ x, P x ∧ w = [Letter.lit x (n + 1)]

/-- A value is in a large type exactly when it passes. -/
theorem atom_ofType_big {P : α → Prop} {x : α} {n : Nat} : ofType (atom x n) (big P n) ↔ P x := by
  unfold ofType; rw [Lift_atom]
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := h [Letter.lit x (n + 1)] rfl
    cases e; exact hy
  · intro h w hw; cases hw; exact ⟨x, h, rfl⟩

/-- Every atom of the tuple sits on level `n`. -/
def allLevel (n : Nat) (w : Word α) : Prop := ∀ l ∈ w, l.isLevel n = true

theorem allLevel_liftW {n : Nat} {w : Word α} : allLevel (n + 1) (liftW w) ↔ allLevel n w := by
  constructor
  · intro h l hl
    have := h l.lift (List.mem_map_of_mem hl)
    rw [Letter.isLevel_lift] at this; exact this
  · intro h l' hl'
    have hl'' : l' ∈ w.map Letter.lift := hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl''
    rw [Letter.isLevel_lift]; exact h l hl

/-- `Univ n`: everything on level `n`. Tuples, records, boxes and functions included. It sits
on level `n + 1` itself. -/
def Univ (n : Nat) : Lang α := allLevel (n + 1)

/-- `e :: Univ n` is a check of the level and nothing else. -/
theorem ofType_Univ {e : Lang α} {n : Nat} : ofType e (Univ n) ↔ ∀ w, e w → allLevel n w := by
  constructor
  · intro h w hw; exact allLevel_liftW.mp (h (liftW w) ⟨w, hw, rfl⟩)
  · rintro h _ ⟨u, hu, rfl⟩; exact allLevel_liftW.mpr (h u hu)

theorem atom_ofType_Univ (x : α) (n : Nat) : ofType (atom x n) (Univ n) :=
  ofType_Univ.mpr fun w hw l hl => by
    cases hw; simp at hl; subst hl; simp [Letter.isLevel]

/-- Every type is within the universe of its level: each level has a top. -/
theorem big_within_Univ (P : α → Prop) (n : Nat) : within (big P n) (Univ n) := by
  rintro w ⟨x, _, rfl⟩ l hl
  simp at hl; subst hl; simp [Letter.isLevel]

theorem big_ofType_Univ (P : α → Prop) (n : Nat) : ofType (big P n) (Univ (n + 1)) :=
  ofType_Univ.mpr (big_within_Univ P n)

theorem Univ_ofType_Univ (n : Nat) : ofType (Univ n : Lang α) (Univ (n + 1)) :=
  ofType_Univ.mpr fun _ h => h

/-- No universe is in itself, as soon as there is one atom. -/
theorem Univ_not_ofType_self (x : α) (n : Nat) : ¬ ofType (Univ n : Lang α) (Univ n) := by
  intro h
  have h1 : (Univ n : Lang α) [Letter.lit x (n + 1)] := fun l hl => by
    simp at hl; subst hl; simp [Letter.isLevel]
  have := ofType_Univ.mp h _ h1 (Letter.lit x (n + 1)) (by simp)
  simp [Letter.isLevel] at this

/-- `()` has no atoms, so it is in every universe. -/
theorem one_ofType_Univ (n : Nat) : ofType (one : Lang α) (Univ n) :=
  ofType_Univ.mpr fun w hw l hl => by cases hw; simp at hl

/-- A tuple is in a universe when its members are. -/
theorem tup_ofType_Univ {a b : Lang α} {n : Nat} (ha : ofType a (Univ n))
    (hb : ofType b (Univ n)) : ofType (tup a b) (Univ n) := by
  refine ofType_Univ.mpr ?_
  rintro _ ⟨u, v, hu, hv, rfl⟩ l hl
  rcases List.mem_append.mp hl with h | h
  · exact ofType_Univ.mp ha u hu l h
  · exact ofType_Univ.mp hb v hv l h

/-- A box is in the universe of what it holds. -/
theorem box_ofType_Univ {e : Lang α} {n : Nat} (h : ofType e (Univ n)) :
    ofType (box e) (Univ n) := by
  refine ofType_Univ.mpr ?_
  rintro _ ⟨u, hu, rfl⟩ l hl
  simp at hl; subst hl
  have := ofType_Univ.mp h u hu
  simp only [Letter.isLevel, List.all_eq_true]; exact this

/-- A field is in the universe of what it holds, so a record is too: `p: Num :: Univ 1`. -/
theorem field_ofType_Univ {e : Lang α} (l : α) (n : Nat) (h : ofType e (Univ n)) :
    ofType (field l n e) (Univ n) :=
  box_ofType_Univ (tup_ofType_Univ (atom_ofType_Univ l n) h)

/-- `Bool = lift (true | false)`, and it is the sum of the two labels one level up. -/
theorem Bool_is_lift (t f : α) :
    Lift (sum (atom t 0) (atom f 0)) = sum (atom t 1) (atom f 1) := by
  rw [Lift_sum, Lift_atom, Lift_atom]

/-- `true | false` is not `Bool`. -/
theorem values_ne_type (t f : α) : sum (atom t 0) (atom f 0) ≠ sum (atom t 1) (atom f 1) := by
  intro h
  have : sum (atom t 0) (atom f 0) [Letter.lit t 0] := Or.inl rfl
  rw [h] at this
  rcases this with h | h <;> simp [atom, single] at h

/-! ## 7. Projection -/

/-- `t.i` -/
def proj (i : Nat) (t : Lang α) : Lang α := fun w => ∃ u l, t u ∧ u[i]? = some l ∧ w = [l]

theorem proj_sum (i : Nat) (a b : Lang α) : proj i (sum a b) = sum (proj i a) (proj i b) := by
  ext w; constructor
  · rintro ⟨u, l, hu | hu, hl, rfl⟩
    · exact Or.inl ⟨u, l, hu, hl, rfl⟩
    · exact Or.inr ⟨u, l, hu, hl, rfl⟩
  · rintro (⟨u, l, hu, hl, rfl⟩ | ⟨u, l, hu, hl, rfl⟩)
    · exact ⟨u, l, Or.inl hu, hl, rfl⟩
    · exact ⟨u, l, Or.inr hu, hl, rfl⟩

theorem proj_zero (i : Nat) : proj i (zero : Lang α) = zero := by
  ext w; constructor
  · rintro ⟨u, l, hu, _, _⟩; exact hu
  · intro h; exact h.elim

theorem Lift_proj (i : Nat) (t : Lang α) : Lift (proj i t) = proj i (Lift t) := by
  ext w; constructor
  · rintro ⟨_, ⟨u, l, hu, hl, rfl⟩, rfl⟩
    exact ⟨liftW u, l.lift, ⟨u, hu, rfl⟩, by simp [liftW, hl], by simp [liftW]⟩
  · rintro ⟨_, l', ⟨u, hu, rfl⟩, hl, rfl⟩
    simp only [liftW, List.getElem?_map, Option.map_eq_some_iff] at hl
    obtain ⟨l, hl, rfl⟩ := hl
    exact ⟨[l], ⟨u, l, hu, hl, rfl⟩, by simp [liftW]⟩

/-- `t.l`: the sum of the contents of every box in `t` that starts with `l`, at any level. -/
def get (l : α) (t : Lang α) : Lang α :=
  fun w => ∃ u n, t u ∧ Letter.box (Letter.lit l n :: w) ∈ u

theorem get_sum (l : α) (a b : Lang α) : get l (sum a b) = sum (get l a) (get l b) := by
  ext w; constructor
  · rintro ⟨u, n, hu | hu, h⟩
    · exact Or.inl ⟨u, n, hu, h⟩
    · exact Or.inr ⟨u, n, hu, h⟩
  · rintro (⟨u, n, hu, h⟩ | ⟨u, n, hu, h⟩)
    · exact ⟨u, n, Or.inl hu, h⟩
    · exact ⟨u, n, Or.inr hu, h⟩

/-- A label that is missing gives `!`. -/
theorem get_missing (l : α) (t : Lang α)
    (h : ∀ u, t u → ∀ n c, Letter.box (Letter.lit l n :: c) ∉ u) : get l t = zero := by
  ext w; constructor
  · rintro ⟨u, n, hu, hm⟩; exact h u hu n w hm
  · intro h; exact h.elim

theorem get_field (l : α) (n : Nat) (e : Lang α) : get l (field l n e) = e := by
  ext w; constructor
  · rintro ⟨_, m, ⟨_, ⟨_, v, hl, hv, rfl⟩, rfl⟩, hm⟩
    cases hl
    simp at hm
    rw [hm.2]; exact hv
  · intro h
    exact ⟨[Letter.box (Letter.lit l n :: w)], n,
      ⟨Letter.lit l n :: w, ⟨[Letter.lit l n], w, rfl, h, rfl⟩, rfl⟩, by simp⟩

/-- A label that stands twice gives a sum. -/
theorem get_twice (l : α) (n m : Nat) (a b : Lang α) (ha : ∃ w, a w) (hb : ∃ w, b w) :
    get l (tup (field l n a) (field l m b)) = sum a b := by
  obtain ⟨wa, hwa⟩ := ha
  obtain ⟨wb, hwb⟩ := hb
  ext w; constructor
  · rintro ⟨_, k, ⟨_, _, ⟨_, ⟨_, va, hla, hva, rfl⟩, rfl⟩,
      ⟨_, ⟨_, vb, hlb, hvb, rfl⟩, rfl⟩, rfl⟩, hm⟩
    cases hla; cases hlb
    simp at hm
    rcases hm with ⟨_, e⟩ | ⟨_, e⟩
    · rw [e]; exact Or.inl hva
    · rw [e]; exact Or.inr hvb
  · have fa : ∀ v, a v → field l n a [Letter.box (Letter.lit l n :: v)] := fun v hv =>
      ⟨Letter.lit l n :: v, ⟨[Letter.lit l n], v, rfl, hv, rfl⟩, rfl⟩
    have fb : ∀ v, b v → field l m b [Letter.box (Letter.lit l m :: v)] := fun v hv =>
      ⟨Letter.lit l m :: v, ⟨[Letter.lit l m], v, rfl, hv, rfl⟩, rfl⟩
    rintro (h | h)
    · exact ⟨_, n, ⟨_, _, fa w h, fb wb hwb, rfl⟩, by simp⟩
    · exact ⟨_, m, ⟨_, _, fa wa hwa, fb w h, rfl⟩, by simp⟩

theorem Lift_get (l : α) (t : Lang α) : Lift (get l t) = get l (Lift t) := by
  ext w; constructor
  · rintro ⟨c, ⟨u, n, hu, hm⟩, rfl⟩
    refine ⟨liftW u, n + 1, ⟨u, hu, rfl⟩, ?_⟩
    have := List.mem_map_of_mem (f := Letter.lift) hm
    simpa [liftW, Letter.lift] using this
  · rintro ⟨_, n, ⟨u, hu, rfl⟩, hm⟩
    simp only [liftW, List.mem_map] at hm
    obtain ⟨x, hx, e⟩ := hm
    match x, hx, e with
    | .lit _ _, _, e => simp [Letter.lift] at e
    | .arr _ _, _, e => simp [Letter.lift] at e
    | .box [], _, e => simp [Letter.lift] at e
    | .box (.box _ :: _), _, e => simp [Letter.lift] at e
    | .box (.arr _ _ :: _), _, e => simp [Letter.lift] at e
    | .box (.lit l' n' :: c), hx, e =>
      simp [Letter.lift] at e
      obtain ⟨⟨rfl, _⟩, rfl⟩ := e
      exact ⟨c, ⟨u, n', hu, hx⟩, rfl⟩

theorem proj_mono (i : Nat) {a b : Lang α} (h : within a b) : within (proj i a) (proj i b) := by
  rintro w ⟨u, l, hu, hl, rfl⟩; exact ⟨u, l, h u hu, hl, rfl⟩

theorem get_mono (l : α) {a b : Lang α} (h : within a b) : within (get l a) (get l b) := by
  rintro w ⟨u, n, hu, hm⟩; exact ⟨u, n, h u hu, hm⟩

/-- Past the end there is nothing. -/
theorem proj_one (i : Nat) : proj i (one : Lang α) = zero := by
  ext w; constructor
  · rintro ⟨u, l, hu, hl, _⟩; cases hu; simp at hl
  · intro h; exact h.elim

/-- `(x, b).0 = x`, unless `b` is `!`. -/
theorem proj_head (x : α) (n : Nat) (b : Lang α) (hb : ∃ v, b v) :
    proj 0 (tup (atom x n) b) = atom x n := by
  obtain ⟨v, hv⟩ := hb
  ext w; constructor
  · rintro ⟨_, l, ⟨u, v', hu, _, rfl⟩, hl, rfl⟩
    cases hu; simp at hl; subst hl; rfl
  · intro h; cases h
    exact ⟨Letter.lit x n :: v, Letter.lit x n, ⟨[Letter.lit x n], v, rfl, hv, rfl⟩, by simp, rfl⟩

/-- `(x, b).(i + 1) = b.i` -/
theorem proj_tail (x : α) (n i : Nat) (b : Lang α) :
    proj (i + 1) (tup (atom x n) b) = proj i b := by
  ext w; constructor
  · rintro ⟨_, l, ⟨u, v, hu, hv, rfl⟩, hl, rfl⟩
    cases hu; simp at hl; exact ⟨v, l, hv, hl, rfl⟩
  · rintro ⟨v, l, hv, hl, rfl⟩
    exact ⟨Letter.lit x n :: v, l, ⟨[Letter.lit x n], v, rfl, hv, rfl⟩, by simpa using hl, rfl⟩

/-- `t :: T` gives `t.i :: T.i`. -/
theorem ofType_proj (i : Nat) {t T : Lang α} (h : ofType t T) : ofType (proj i t) (proj i T) := by
  unfold ofType; rw [Lift_proj]; exact proj_mono i h

/-- `t :: T` gives `t.l :: T.l`. -/
theorem ofType_get (l : α) {t T : Lang α} (h : ofType t T) : ofType (get l t) (get l T) := by
  unfold ofType; rw [Lift_get]; exact get_mono l h

/-- The values whose lift is in `D`. -/
def unlift (D : Lang α) : Lang α := fun w => D (liftW w)

theorem Lift_mono {a b : Lang α} (h : within a b) : within (Lift a) (Lift b) :=
  Lift_within.mpr h

theorem box_mono {a b : Lang α} (h : within a b) : within (box a) (box b) := box_within.mpr h

/-! ## 8. Functions as values

A function is an ordinary term: the sum of its steps. A step `arr β b` says "given all of the
tuples in `β`, the tuple `b` is among the answers". So a function sits in a tuple, in a box, in
a sum next to numbers, and can be the answer of another function. -/

/-- A sum of finitely many tuples. -/
def ofList (β : List (Word α)) : Lang α := fun u => u ∈ β

/-- `F X` for one function: a step answers when the argument holds everything it asks for. -/
def App (F X : Lang α) : Lang α := fun b => ∃ β, F [Letter.arr β b] ∧ ∀ u ∈ β, X u

/-- The function position is linear, as a law of sums: `(F | G) X = F X | G X`. -/
theorem App_sum (F G X : Lang α) : App (sum F G) X = sum (App F X) (App G X) := by
  ext b; constructor
  · rintro ⟨β, hF | hG, hX⟩
    · exact Or.inl ⟨β, hF, hX⟩
    · exact Or.inr ⟨β, hG, hX⟩
  · rintro (⟨β, hF, hX⟩ | ⟨β, hG, hX⟩)
    · exact ⟨β, Or.inl hF, hX⟩
    · exact ⟨β, Or.inr hG, hX⟩

theorem App_zero (X : Lang α) : App zero X = zero := by
  ext b; constructor
  · rintro ⟨_, h, _⟩; exact h
  · intro h; exact h.elim

/-- Applying something that is not a function gives `!`. -/
theorem App_atom (x : α) (n : Nat) (X : Lang α) : App (atom x n) X = zero := by
  ext b; constructor
  · rintro ⟨_, h, _⟩; simp [atom, single] at h
  · intro h; exact h.elim

/-- The law: a bigger function or a bigger argument gives a bigger result. -/
theorem App_mono {F F' X X' : Lang α} (hF : within F F') (hX : within X X') :
    within (App F X) (App F' X') := by
  rintro b ⟨β, h, hβ⟩; exact ⟨β, hF _ h, fun u hu => hX u (hβ u hu)⟩

theorem liftW_arr (β : List (Word α)) (b : Word α) :
    liftW [Letter.arr β b] = [Letter.arr (β.map liftW) (liftW b)] := by
  show [Letter.lift (Letter.arr β b)] = _
  simp only [Letter.lift]; rfl

theorem ofList_map_liftW (β : List (Word α)) : ofList (β.map liftW) = Lift (ofList β) := by
  ext w; constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact List.mem_map_of_mem hu

/-- What a body does is settled by what it does on finite parts of its argument. -/
def Cont (φ : Lang α → Lang α) : Prop :=
  ∀ X b, φ X b ↔ ∃ β, (∀ u ∈ β, X u) ∧ φ (ofList β) b

theorem Cont.mono {φ : Lang α → Lang α} (h : Cont φ) {X Y : Lang α} (hXY : within X Y) :
    within (φ X) (φ Y) := by
  intro b hb
  obtain ⟨β, hβ, hφ⟩ := (h X b).mp hb
  exact (h Y b).mpr ⟨β, fun u hu => hXY u (hβ u hu), hφ⟩

theorem Cont_id : Cont (fun X : Lang α => X) := by
  intro X b; constructor
  · intro h
    exact ⟨[b], fun u hu => by rw [List.mem_singleton.mp hu]; exact h, by simp [ofList]⟩
  · rintro ⟨β, hβ, hb⟩; exact hβ b hb

theorem Cont_const (c : Lang α) : Cont (fun _ : Lang α => c) := by
  intro X b; constructor
  · intro h; exact ⟨[], by simp, h⟩
  · rintro ⟨_, _, h⟩; exact h

theorem ofList_append_left (β γ : List (Word α)) : within (ofList β) (ofList (β ++ γ)) :=
  fun _ h => List.mem_append_left γ h

theorem ofList_append_right (β γ : List (Word α)) : within (ofList γ) (ofList (β ++ γ)) :=
  fun _ h => List.mem_append_right β h

theorem all_append {X : Lang α} {β γ : List (Word α)} (hβ : ∀ u ∈ β, X u) (hγ : ∀ u ∈ γ, X u) :
    ∀ u ∈ β ++ γ, X u := by
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · exact hβ u h
  · exact hγ u h

theorem Cont_tup {φ ψ : Lang α → Lang α} (hφ : Cont φ) (hψ : Cont ψ) :
    Cont (fun X => tup (φ X) (ψ X)) := by
  intro X w; constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    obtain ⟨β, hβ, hu'⟩ := (hφ X u).mp hu
    obtain ⟨γ, hγ, hv'⟩ := (hψ X v).mp hv
    exact ⟨β ++ γ, all_append hβ hγ, u, v, hφ.mono (ofList_append_left β γ) u hu',
      hψ.mono (ofList_append_right β γ) v hv', rfl⟩
  · rintro ⟨β, hβ, u, v, hu, hv, rfl⟩
    exact ⟨u, v, hφ.mono hβ u hu, hψ.mono hβ v hv, rfl⟩

theorem Cont_sum {φ ψ : Lang α → Lang α} (hφ : Cont φ) (hψ : Cont ψ) :
    Cont (fun X => sum (φ X) (ψ X)) := by
  intro X w; constructor
  · rintro (h | h)
    · obtain ⟨β, hβ, h'⟩ := (hφ X w).mp h; exact ⟨β, hβ, Or.inl h'⟩
    · obtain ⟨β, hβ, h'⟩ := (hψ X w).mp h; exact ⟨β, hβ, Or.inr h'⟩
  · rintro ⟨β, hβ, h | h⟩
    · exact Or.inl (hφ.mono hβ w h)
    · exact Or.inr (hψ.mono hβ w h)

/-- An operation that works alternative by alternative. -/
def Lin (g : Lang α → Lang α) : Prop :=
  ∃ R : Word α → Word α → Prop, ∀ Y b, g Y b ↔ ∃ y, Y y ∧ R y b

theorem Cont_lin {φ g : Lang α → Lang α} (hφ : Cont φ) (hg : Lin g) : Cont (fun X => g (φ X)) := by
  obtain ⟨R, hR⟩ := hg
  intro X b; constructor
  · intro h
    obtain ⟨y, hy, hr⟩ := (hR _ b).mp h
    obtain ⟨β, hβ, hy'⟩ := (hφ X y).mp hy
    exact ⟨β, hβ, (hR _ b).mpr ⟨y, hy', hr⟩⟩
  · rintro ⟨β, hβ, h⟩
    obtain ⟨y, hy, hr⟩ := (hR _ b).mp h
    exact (hR _ b).mpr ⟨y, hφ.mono hβ y hy, hr⟩

theorem Lin_box : Lin (box : Lang α → Lang α) :=
  ⟨fun y b => b = [Letter.box y], fun _ _ => Iff.rfl⟩

theorem Lin_Lift : Lin (Lift : Lang α → Lang α) :=
  ⟨fun y b => b = liftW y, fun _ _ => Iff.rfl⟩

theorem Lin_proj (i : Nat) : Lin (proj i : Lang α → Lang α) :=
  ⟨fun u b => ∃ l, u[i]? = some l ∧ b = [l], fun Y b => by
    constructor
    · rintro ⟨u, l, hu, hl, rfl⟩; exact ⟨u, hu, l, hl, rfl⟩
    · rintro ⟨u, hu, l, hl, rfl⟩; exact ⟨u, l, hu, hl, rfl⟩⟩

theorem Lin_get (l : α) : Lin (get l : Lang α → Lang α) :=
  ⟨fun u b => ∃ n, Letter.box (Letter.lit l n :: b) ∈ u, fun Y b => by
    constructor
    · rintro ⟨u, n, hu, hm⟩; exact ⟨u, hu, n, hm⟩
    · rintro ⟨u, hu, n, hm⟩; exact ⟨u, n, hu, hm⟩⟩

theorem finite_all {ψ : Lang α → Lang α} (hψ : Cont ψ) (X : Lang α) :
    ∀ γ : List (Word α), (∀ u ∈ γ, ψ X u) →
      ∃ β, (∀ v ∈ β, X v) ∧ ∀ u ∈ γ, ψ (ofList β) u
  | [], _ => ⟨[], by simp, by simp⟩
  | u :: γ, h => by
    obtain ⟨β₁, h₁, hu⟩ := (hψ X u).mp (h u (by simp))
    obtain ⟨β₂, h₂, hγ⟩ := finite_all hψ X γ (fun v hv => h v (by simp [hv]))
    refine ⟨β₁ ++ β₂, all_append h₁ h₂, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hψ.mono (ofList_append_left β₁ β₂) _ hu
    · exact hψ.mono (ofList_append_right β₁ β₂) _ (hγ v hv)

/-- The value of `(x :: D) => φ x`: every step that asks for something, all of it in `D`. -/
def graph (D : Lang α) (φ : Lang α → Lang α) : Lang α :=
  fun w => ∃ β b, w = [Letter.arr β b] ∧ β ≠ [] ∧ (∀ u ∈ β, D (liftW u)) ∧ φ (ofList β) b

theorem graph_step {D : Lang α} {φ : Lang α → Lang α} {β : List (Word α)} {b : Word α} :
    graph D φ [Letter.arr β b] ↔ β ≠ [] ∧ (∀ u ∈ β, D (liftW u)) ∧ φ (ofList β) b := by
  constructor
  · rintro ⟨β', b', e, h⟩
    simp at e
    obtain ⟨rfl, rfl⟩ := e
    exact h
  · intro h; exact ⟨β, b, rfl, h⟩

theorem graph_single (D : Lang α) (φ : Lang α → Lang α) :
    ∀ t, graph D φ t → ∃ β b, t = [Letter.arr β b] :=
  fun _ ⟨β, b, e, _⟩ => ⟨β, b, e⟩

/-- Applying a function value runs its body on the part of the argument that fits. A function
needs something to answer: on `!` it gives `!`. -/
theorem App_graph {φ : Lang α → Lang α} (h : Cont φ) (D X : Lang α) :
    App (graph D φ) X
      = fun b => (∃ u, X u ∧ D (liftW u)) ∧ φ (fun u => X u ∧ D (liftW u)) b := by
  ext b; constructor
  · rintro ⟨β, hF, hX⟩
    obtain ⟨hne, hD, hφ⟩ := graph_step.mp hF
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil β hne
    exact ⟨⟨u, hX u hu, hD u hu⟩, h.mono (fun u hu => ⟨hX u hu, hD u hu⟩) b hφ⟩
  · rintro ⟨⟨u, hXu, hDu⟩, hb⟩
    obtain ⟨β, hβ, hφ⟩ := (h _ b).mp hb
    refine ⟨u :: β, graph_step.mpr ⟨by simp, ?_, ?_⟩, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hDu
      · exact (hβ v hv).2
    · exact h.mono (fun v hv => List.mem_cons_of_mem u hv) b hφ
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hXu
      · exact (hβ v hv).1

theorem App_graph_zero (D : Lang α) (φ : Lang α → Lang α) : App (graph D φ) zero = zero := by
  ext b; constructor
  · rintro ⟨β, hF, hX⟩
    obtain ⟨hne, _, _⟩ := graph_step.mp hF
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil β hne
    exact hX u hu
  · intro h; exact h.elim

theorem graph_mono {D : Lang α} {φ φ' : Lang α → Lang α} (h : ∀ X, within (φ X) (φ' X)) :
    within (graph D φ) (graph D φ') := by
  rintro _ ⟨β, b, rfl, hne, hD, hb⟩; exact ⟨β, b, rfl, hne, hD, h _ b hb⟩

theorem Cont_graph (D : Lang α) {Φ : Lang α → Lang α → Lang α}
    (h : ∀ Y, Cont (fun X => Φ X Y)) : Cont (fun X => graph D (Φ X)) := by
  intro X w; constructor
  · rintro ⟨γ, b, rfl, hne, hD, hb⟩
    obtain ⟨β, hβ, hb'⟩ := (h (ofList γ) X b).mp hb
    exact ⟨β, hβ, γ, b, rfl, hne, hD, hb'⟩
  · rintro ⟨β, hβ, γ, b, rfl, hne, hD, hb⟩
    exact ⟨γ, b, rfl, hne, hD, (h (ofList γ)).mono hβ b hb⟩

/-- A function in a record comes out as it went in. -/
theorem fn_in_record (l : α) (n : Nat) (F X : Lang α) : App (get l (field l n F)) X = App F X := by
  rw [get_field]

/-! ## 9. Tuples of functions -/

/-- A tuple of steps, read as one: the questions of each member, and the answers side by
side. Nothing when a member is not a step. -/
def steps : Word α → Option (List (List (Word α)) × Word α)
  | [] => some ([], [])
  | .arr β b :: t => (steps t).map fun p => (β :: p.1, b ++ p.2)
  | .lit _ _ :: _ => none
  | .box _ :: _ => none

/-- Every way to put one tuple from each question side by side. -/
def prodList : List (List (Word α)) → List (Word α)
  | [] => [[]]
  | β :: qs => β.flatMap fun u => (prodList qs).map fun v => u ++ v

theorem mem_prodList_cons {β : List (Word α)} {qs : List (List (Word α))} {w : Word α} :
    w ∈ prodList (β :: qs) ↔ ∃ u ∈ β, ∃ v ∈ prodList qs, w = u ++ v := by
  simp only [prodList, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩

theorem mem_prodList_one {β : List (Word α)} {w : Word α} : w ∈ prodList [β] ↔ w ∈ β := by
  rw [mem_prodList_cons]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    simp [prodList] at hv
    subst hv
    simpa using hu
  · intro h; exact ⟨w, h, [], by simp [prodList], by simp⟩

/-- `T X` for any term in function position. A tuple of steps answers when the argument holds
every way of putting its questions side by side. -/
def Apply (T X : Lang α) : Lang α :=
  fun r => ∃ t qs, T t ∧ steps t = some (qs, r) ∧ ∀ u ∈ prodList qs, X u

theorem steps_one (β : List (Word α)) (b : Word α) : steps [Letter.arr β b] = some ([β], b) := by
  simp [steps]

theorem steps_two (β : List (Word α)) (b : Word α) (γ : List (Word α)) (c : Word α) :
    steps [Letter.arr β b, Letter.arr γ c] = some ([β, γ], b ++ c) := by
  simp [steps]

theorem Apply_sum (T U X : Lang α) : Apply (sum T U) X = sum (Apply T X) (Apply U X) := by
  ext r; constructor
  · rintro ⟨t, qs, hT | hU, hs, hX⟩
    · exact Or.inl ⟨t, qs, hT, hs, hX⟩
    · exact Or.inr ⟨t, qs, hU, hs, hX⟩
  · rintro (⟨t, qs, hT, hs, hX⟩ | ⟨t, qs, hU, hs, hX⟩)
    · exact ⟨t, qs, Or.inl hT, hs, hX⟩
    · exact ⟨t, qs, Or.inr hU, hs, hX⟩

theorem Apply_zero (X : Lang α) : Apply zero X = zero := by
  ext r; constructor
  · rintro ⟨_, _, h, _⟩; exact h
  · intro h; exact h.elim

/-- The law, for any term in function position. -/
theorem Apply_mono {T T' X X' : Lang α} (hT : within T T') (hX : within X X') :
    within (Apply T X) (Apply T' X') := by
  rintro r ⟨t, qs, ht, hs, hq⟩; exact ⟨t, qs, hT t ht, hs, fun u hu => hX u (hq u hu)⟩

theorem Apply_guard (P : Prop) (F X : Lang α) :
    Apply (fun t => P ∧ F t) X = fun r => P ∧ Apply F X r := by
  ext r; constructor
  · rintro ⟨t, qs, ⟨hP, ht⟩, hs, hq⟩; exact ⟨hP, t, qs, ht, hs, hq⟩
  · rintro ⟨hP, t, qs, ht, hs, hq⟩; exact ⟨t, qs, ⟨hP, ht⟩, hs, hq⟩

/-- For one function it is plain application: `(f) = f`. -/
theorem Apply_one {F : Lang α} (hF : ∀ t, F t → ∃ β b, t = [Letter.arr β b]) (X : Lang α) :
    Apply F X = App F X := by
  ext r; constructor
  · rintro ⟨t, qs, ht, hs, hX⟩
    obtain ⟨β, b, rfl⟩ := hF t ht
    rw [steps_one] at hs
    simp at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨β, ht, fun u hu => hX u (mem_prodList_one.mpr hu)⟩
  · rintro ⟨β, hF', hX⟩
    exact ⟨[Letter.arr β r], [β], hF', steps_one β r,
      fun u hu => hX u (mem_prodList_one.mp hu)⟩

/-- `() () = ()` -/
theorem Apply_unit : Apply (one : Lang α) one = one := by
  ext r; constructor
  · rintro ⟨t, qs, ht, hs, _⟩
    cases ht
    simp [steps] at hs
    exact hs.2
  · intro h
    cases h
    exact ⟨[], [], rfl, rfl, fun u hu => by simp [prodList] at hu; exact hu⟩

/-- `(F, G) X`: a step of `F` and a step of `G` answer together when `X` holds every tuple
made of one question of each. -/
theorem Apply_tup {F G : Lang α} (hF : ∀ t, F t → ∃ β b, t = [Letter.arr β b])
    (hG : ∀ t, G t → ∃ β b, t = [Letter.arr β b]) (X : Lang α) (r : Word α) :
    Apply (tup F G) X r ↔ ∃ β b γ c, F [Letter.arr β b] ∧ G [Letter.arr γ c] ∧
      (∀ u ∈ β, ∀ v ∈ γ, X (u ++ v)) ∧ r = b ++ c := by
  constructor
  · rintro ⟨_, qs, ⟨s, t, hs, ht, rfl⟩, hst, hX⟩
    obtain ⟨β, b, rfl⟩ := hF s hs
    obtain ⟨γ, c, rfl⟩ := hG t ht
    have e : steps ([Letter.arr β b] ++ [Letter.arr γ c]) = some ([β, γ], b ++ c) :=
      steps_two β b γ c
    rw [e] at hst
    simp at hst
    obtain ⟨rfl, rfl⟩ := hst
    refine ⟨β, b, γ, c, hs, ht, fun u hu v hv => hX _ ?_, rfl⟩
    exact mem_prodList_cons.mpr ⟨u, hu, v, mem_prodList_one.mpr hv, rfl⟩
  · rintro ⟨β, b, γ, c, hF', hG', hX, rfl⟩
    refine ⟨[Letter.arr β b, Letter.arr γ c], [β, γ], ⟨_, _, hF', hG', rfl⟩,
      steps_two β b γ c, ?_⟩
    intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_prodList_cons.mp hw
    exact hX u hu v (mem_prodList_one.mp hv)

/-- `(f, g) (x, y) = (f x, g y)`, where `dom f` has one length and both sides fit. -/
theorem zip_pair {φ ψ : Lang α → Lang α} (hφ : Cont φ) (hψ : Cont ψ) (D E : Lang α) (n : Nat)
    (hn : ∀ u, D (liftW u) → u.length = n) (x y : Lang α)
    (hx : within x (unlift D)) (hy : within y (unlift E)) (ex : ∃ u, x u) (ey : ∃ v, y v) :
    Apply (tup (graph D φ) (graph E ψ)) (tup x y) = tup (φ x) (ψ y) := by
  obtain ⟨u₀, hu₀⟩ := ex
  obtain ⟨v₀, hv₀⟩ := ey
  ext r
  rw [Apply_tup (graph_single D φ) (graph_single E ψ)]
  constructor
  · rintro ⟨β, b, γ, c, hF, hG, hX, rfl⟩
    obtain ⟨hβne, hβD, hb⟩ := graph_step.mp hF
    obtain ⟨hγne, _, hc⟩ := graph_step.mp hG
    obtain ⟨u₁, hu₁⟩ := List.exists_mem_of_ne_nil β hβne
    obtain ⟨v₁, hv₁⟩ := List.exists_mem_of_ne_nil γ hγne
    have key : ∀ u ∈ β, ∀ v ∈ γ, x u ∧ y v := by
      intro u hu v hv
      obtain ⟨u', v', hu', hv', e⟩ := hX u hu v hv
      have hl : u.length = u'.length := by rw [hn u (hβD u hu), hn u' (hx u' hu')]
      obtain ⟨e₁, e₂⟩ := List.append_inj e hl
      rw [e₁, e₂]; exact ⟨hu', hv'⟩
    exact ⟨b, c, hφ.mono (fun u hu => (key u hu v₁ hv₁).1) b hb,
      hψ.mono (fun v hv => (key u₁ hu₁ v hv).2) c hc, rfl⟩
  · rintro ⟨b, c, hb, hc, rfl⟩
    obtain ⟨β, hβ, hb'⟩ := (hφ x b).mp hb
    obtain ⟨γ, hγ, hc'⟩ := (hψ y c).mp hc
    have hxβ : ∀ u ∈ u₀ :: β, x u := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hu₀
      · exact hβ u hu
    have hyγ : ∀ v ∈ v₀ :: γ, y v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hv₀
      · exact hγ v hv
    refine ⟨u₀ :: β, b, v₀ :: γ, c,
      graph_step.mpr ⟨by simp, fun u hu => hx u (hxβ u hu),
        hφ.mono (fun v hv => List.mem_cons_of_mem _ hv) b hb'⟩,
      graph_step.mpr ⟨by simp, fun v hv => hy v (hyγ v hv),
        hψ.mono (fun v hv => List.mem_cons_of_mem _ hv) c hc'⟩, ?_, rfl⟩
    intro u hu v hv
    exact ⟨u, v, hxβ u hu, hyγ v hv, rfl⟩

/-- Every step asks for something. -/
def StrictF (F : Lang α) : Prop := ∀ β b, F [Letter.arr β b] → β ≠ []

theorem graph_strict (D : Lang α) (φ : Lang α → Lang α) : StrictF (graph D φ) :=
  fun _ _ h => (graph_step.mp h).1

/-- For one tuple as argument: one term per cut, and nothing else. -/
theorem zip_single {F G : Lang α} (hF : ∀ t, F t → ∃ β b, t = [Letter.arr β b])
    (hG : ∀ t, G t → ∃ β b, t = [Letter.arr β b]) (sF : StrictF F) (sG : StrictF G)
    (w r : Word α) :
    Apply (tup F G) (single w) r ↔ ∃ u v b c, w = u ++ v ∧ r = b ++ c ∧
      App F (single u) b ∧ App G (single v) c := by
  rw [Apply_tup hF hG]
  constructor
  · rintro ⟨β, b, γ, c, hF', hG', hX, rfl⟩
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil β (sF β b hF')
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil γ (sG γ c hG')
    have huv : u ++ v = w := hX u hu v hv
    refine ⟨u, v, b, c, huv.symm, rfl, ⟨β, hF', fun u' hu' => ?_⟩, ⟨γ, hG', fun v' hv' => ?_⟩⟩
    · have e : u' ++ v = u ++ v := (hX u' hu' v hv).trans huv.symm
      show u' = u
      simpa using e
    · have e : u ++ v' = u ++ v := (hX u hu v' hv').trans huv.symm
      show v' = v
      simpa using e
  · rintro ⟨u, v, b, c, rfl, rfl, ⟨β, hF', hβ⟩, ⟨γ, hG', hγ⟩⟩
    refine ⟨β, b, γ, c, hF', hG', fun u' hu' v' hv' => ?_, rfl⟩
    have e₁ : u' = u := hβ u' hu'
    have e₂ : v' = v := hγ v' hv'
    rw [e₁, e₂]; rfl

/-- `(id, id) X` is the part of `X` that can be cut, and nothing more. -/
theorem zip_id (D E X : Lang α) (r : Word α) :
    Apply (tup (graph D fun x => x) (graph E fun x => x)) X r ↔
      X r ∧ ∃ u v, r = u ++ v ∧ D (liftW u) ∧ E (liftW v) := by
  rw [Apply_tup (graph_single _ _) (graph_single _ _)]
  constructor
  · rintro ⟨β, b, γ, c, hF, hG, hX, rfl⟩
    obtain ⟨_, hβD, hb⟩ := graph_step.mp hF
    obtain ⟨_, hγE, hc⟩ := graph_step.mp hG
    exact ⟨hX b hb c hc, b, c, rfl, hβD b hb, hγE c hc⟩
  · rintro ⟨hr, u, v, rfl, hu, hv⟩
    refine ⟨[u], u, [v], v,
      graph_step.mpr ⟨by simp, fun u' hu' => by rw [List.mem_singleton.mp hu']; exact hu,
        by simp [ofList]⟩,
      graph_step.mpr ⟨by simp, fun v' hv' => by rw [List.mem_singleton.mp hv']; exact hv,
        by simp [ofList]⟩, ?_, rfl⟩
    intro u' hu' v' hv'
    rw [List.mem_singleton.mp hu', List.mem_singleton.mp hv']; exact hr

theorem steps_liftW : ∀ t : Word α,
    steps (liftW t) = (steps t).map fun p => (p.1.map (fun β => β.map liftW), liftW p.2)
  | [] => by simp [steps, liftW]
  | .arr β b :: t => by
    have ih := steps_liftW t
    have e : liftW (Letter.arr β b :: t) = Letter.arr (β.map liftW) (liftW b) :: liftW t := by
      show Letter.lift (Letter.arr β b) :: liftW t = _
      simp only [Letter.lift]; rfl
    rw [e]
    simp only [steps]
    rw [ih]
    cases steps t with
    | none => rfl
    | some p => simp [liftW_append]
  | .lit a n :: t => by simp [steps, liftW, Letter.lift]
  | .box w :: t => by simp [steps, liftW, Letter.lift]

theorem mem_prodList_lift : ∀ (qs : List (List (Word α))) (w : Word α),
    w ∈ prodList (qs.map fun β => β.map liftW) ↔ ∃ u ∈ prodList qs, w = liftW u
  | [], w => by simp [prodList, liftW]
  | β :: qs, w => by
    have ih := mem_prodList_lift qs
    rw [List.map_cons, mem_prodList_cons]
    constructor
    · rintro ⟨u', hu', v', hv', rfl⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
      obtain ⟨v, hv, rfl⟩ := (ih v').mp hv'
      exact ⟨u ++ v, mem_prodList_cons.mpr ⟨u, hu, v, hv, rfl⟩, (liftW_append u v).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_prodList_cons.mp hx
      exact ⟨liftW u, List.mem_map_of_mem hu, liftW v, (ih _).mpr ⟨v, hv, rfl⟩,
        liftW_append u v⟩

/-- `lift (T X) = (lift T) (lift X)`, for any term in function position. -/
theorem Lift_Apply (T X : Lang α) : Lift (Apply T X) = Apply (Lift T) (Lift X) := by
  ext w; constructor
  · rintro ⟨r, ⟨t, qs, ht, hs, hX⟩, rfl⟩
    refine ⟨liftW t, qs.map (fun β => β.map liftW), ⟨t, ht, rfl⟩,
      by rw [steps_liftW, hs]; rfl, ?_⟩
    intro u' hu'
    obtain ⟨u, hu, rfl⟩ := (mem_prodList_lift qs u').mp hu'
    exact ⟨u, hX u hu, rfl⟩
  · rintro ⟨_, qs', ⟨t, ht, rfl⟩, hs, hX⟩
    rw [steps_liftW] at hs
    cases h : steps t with
    | none => rw [h] at hs; simp at hs
    | some p =>
      rw [h] at hs
      simp at hs
      obtain ⟨rfl, rfl⟩ := hs
      refine ⟨p.2, ⟨t, p.1, ht, h, fun u hu => ?_⟩, rfl⟩
      exact Lift_liftW.mp (hX (liftW u) ((mem_prodList_lift p.1 _).mpr ⟨u, hu, rfl⟩))

theorem Lift_App (F X : Lang α) (hF : ∀ t, F t → ∃ β b, t = [Letter.arr β b]) :
    Lift (App F X) = App (Lift F) (Lift X) := by
  rw [← Apply_one hF, Lift_Apply, Apply_one]
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨β, b, rfl⟩ := hF t ht
  exact ⟨_, _, liftW_arr β b⟩

theorem Cont_apply {φ ψ : Lang α → Lang α} (hφ : Cont φ) (hψ : Cont ψ) :
    Cont (fun X => Apply (φ X) (ψ X)) := by
  intro X r; constructor
  · rintro ⟨t, qs, ht, hs, hq⟩
    obtain ⟨β₁, h₁, ht'⟩ := (hφ X t).mp ht
    obtain ⟨β₂, h₂, hq'⟩ := finite_all hψ X (prodList qs) hq
    exact ⟨β₁ ++ β₂, all_append h₁ h₂, t, qs, hφ.mono (ofList_append_left β₁ β₂) t ht', hs,
      fun u hu => hψ.mono (ofList_append_right β₁ β₂) u (hq' u hu)⟩
  · rintro ⟨β, hβ, t, qs, ht, hs, hq⟩
    exact ⟨t, qs, hφ.mono hβ t ht, hs, fun u hu => hψ.mono hβ u (hq u hu)⟩

/-! ## 10. What a function takes and gives -/

/-- `dom T`: everything `T` asks for, one level up. -/
def dom (T : Lang α) : Lang α :=
  fun w => ∃ t qs r u, T t ∧ steps t = some (qs, r) ∧ u ∈ prodList qs ∧ w = liftW u

/-- `cod T`: everything `T` can answer, one level up. -/
def cod (T : Lang α) : Lang α :=
  fun w => ∃ t qs r, T t ∧ steps t = some (qs, r) ∧ w = liftW r

theorem dom_sum (T U : Lang α) : dom (sum T U) = sum (dom T) (dom U) := by
  ext w; constructor
  · rintro ⟨t, qs, r, u, hT | hU, h⟩
    · exact Or.inl ⟨t, qs, r, u, hT, h⟩
    · exact Or.inr ⟨t, qs, r, u, hU, h⟩
  · rintro (⟨t, qs, r, u, hT, h⟩ | ⟨t, qs, r, u, hU, h⟩)
    · exact ⟨t, qs, r, u, Or.inl hT, h⟩
    · exact ⟨t, qs, r, u, Or.inr hU, h⟩

theorem cod_sum (T U : Lang α) : cod (sum T U) = sum (cod T) (cod U) := by
  ext w; constructor
  · rintro ⟨t, qs, r, hT | hU, h⟩
    · exact Or.inl ⟨t, qs, r, hT, h⟩
    · exact Or.inr ⟨t, qs, r, hU, h⟩
  · rintro (⟨t, qs, r, hT, h⟩ | ⟨t, qs, r, hU, h⟩)
    · exact ⟨t, qs, r, Or.inl hT, h⟩
    · exact ⟨t, qs, r, Or.inr hU, h⟩

/-- `dom (f, g) = (dom f, dom g)` -/
theorem dom_tup {F G : Lang α} (hF : ∀ t, F t → ∃ β b, t = [Letter.arr β b])
    (hG : ∀ t, G t → ∃ β b, t = [Letter.arr β b]) : dom (tup F G) = tup (dom F) (dom G) := by
  ext w; constructor
  · rintro ⟨_, qs, r, u, ⟨s, t, hs, ht, rfl⟩, hst, hu, rfl⟩
    obtain ⟨β, b, rfl⟩ := hF s hs
    obtain ⟨γ, c, rfl⟩ := hG t ht
    have e : steps ([Letter.arr β b] ++ [Letter.arr γ c]) = some ([β, γ], b ++ c) :=
      steps_two β b γ c
    rw [e] at hst
    simp at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_prodList_cons.mp hu
    exact ⟨liftW u₁, liftW u₂,
      ⟨_, [β], b, u₁, hs, steps_one β b, mem_prodList_one.mpr hu₁, rfl⟩,
      ⟨_, [γ], c, u₂, ht, steps_one γ c, hu₂, rfl⟩, liftW_append u₁ u₂⟩
  · rintro ⟨_, _, ⟨s, qs₁, b, u₁, hs, hs₁, hu₁, rfl⟩, ⟨t, qs₂, c, u₂, ht, hs₂, hu₂, rfl⟩, rfl⟩
    obtain ⟨β, b', rfl⟩ := hF s hs
    obtain ⟨γ, c', rfl⟩ := hG t ht
    rw [steps_one] at hs₁ hs₂
    simp at hs₁ hs₂
    obtain ⟨rfl, -⟩ := hs₁
    obtain ⟨rfl, -⟩ := hs₂
    exact ⟨_, [β, γ], _, u₁ ++ u₂, ⟨_, _, hs, ht, rfl⟩, steps_two _ _ _ _,
      mem_prodList_cons.mpr ⟨u₁, mem_prodList_one.mp hu₁, u₂, hu₂, rfl⟩,
      (liftW_append u₁ u₂).symm⟩

/-- `cod (f, g) = (cod f, cod g)` -/
theorem cod_tup {F G : Lang α} (hF : ∀ t, F t → ∃ β b, t = [Letter.arr β b])
    (hG : ∀ t, G t → ∃ β b, t = [Letter.arr β b]) : cod (tup F G) = tup (cod F) (cod G) := by
  ext w; constructor
  · rintro ⟨_, qs, r, ⟨s, t, hs, ht, rfl⟩, hst, rfl⟩
    obtain ⟨β, b, rfl⟩ := hF s hs
    obtain ⟨γ, c, rfl⟩ := hG t ht
    have e : steps ([Letter.arr β b] ++ [Letter.arr γ c]) = some ([β, γ], b ++ c) :=
      steps_two β b γ c
    rw [e] at hst
    simp at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact ⟨liftW b, liftW c, ⟨_, [β], b, hs, steps_one β b, rfl⟩,
      ⟨_, [γ], c, ht, steps_one γ c, rfl⟩, liftW_append b c⟩
  · rintro ⟨_, _, ⟨s, qs₁, b, hs, hs₁, rfl⟩, ⟨t, qs₂, c, ht, hs₂, rfl⟩, rfl⟩
    obtain ⟨β, b', rfl⟩ := hF s hs
    obtain ⟨γ, c', rfl⟩ := hG t ht
    rw [steps_one] at hs₁ hs₂
    simp at hs₁ hs₂
    obtain ⟨-, rfl⟩ := hs₁
    obtain ⟨-, rfl⟩ := hs₂
    exact ⟨_, [β, γ], _, ⟨_, _, hs, ht, rfl⟩, steps_two _ _ _ _, (liftW_append _ _).symm⟩

/-- What a function takes is within the domain it was written with. -/
theorem dom_graph_within (D : Lang α) (φ : Lang α → Lang α) : within (dom (graph D φ)) D := by
  rintro _ ⟨t, qs, r, u, ⟨β, b, rfl, _, hD, _⟩, hs, hu, rfl⟩
  rw [steps_one] at hs
  simp at hs
  obtain ⟨rfl, -⟩ := hs
  exact hD u (mem_prodList_one.mp hu)

/-- Whatever a function is given, its result has the type `cod` of it. -/
theorem Apply_ofType_cod (T X : Lang α) : ofType (Apply T X) (cod T) := by
  rintro _ ⟨r, ⟨t, qs, ht, hs, _⟩, rfl⟩; exact ⟨t, qs, r, ht, hs, rfl⟩

/-- Checking a call is making it one level up: if `X :: T` then `F X :: (lift F) T`. -/
theorem Apply_check (F : Lang α) {X T : Lang α} (h : ofType X T) :
    ofType (Apply F X) (Apply (Lift F) T) := by
  unfold ofType; rw [Lift_Apply]; exact Apply_mono (within_refl _) h

/-- When the type of an argument is within a domain, every alternative of the argument fits
that domain. -/
theorem fits_of_type {X T D : Lang α} (hX : ofType X T) (hT : within T D) :
    within X (unlift D) :=
  fun u hu => hT _ (hX _ ⟨u, hu, rfl⟩)

/-! ## 11. The arrow -/

/-- `(x :: A) -> B x`, the value of `(x :: lift A) => B x`. -/
def piV (A : Lang α) (B : Lang α → Lang α) : Lang α := graph (Lift A) B

/-- `A -> B`: the arrow whose right side does not look at `x`. -/
def arrowV (A B : Lang α) : Lang α := piV A (fun _ => B)

/-- `F :: (x :: A) -> B x` is "lift, then within", like `::` on everything else. Unfolded:
every step of `F` asks only for things in `A`, and its answer is in `B` of what it asked. -/
theorem ofType_piV {F A : Lang α} {B : Lang α → Lang α} :
    ofType F (piV A B) ↔
      ∀ w, F w → ∃ β b, w = [Letter.arr β b] ∧ β ≠ [] ∧ (∀ u ∈ β, A (liftW u)) ∧
        B (Lift (ofList β)) (liftW b) := by
  constructor
  · intro h w hw
    obtain ⟨γ, c, e, hne, hγ, hc⟩ := h (liftW w) ⟨w, hw, rfl⟩
    match w, e with
    | [Letter.arr β b], e =>
      rw [liftW_arr] at e
      simp at e
      obtain ⟨rfl, rfl⟩ := e
      rw [ofList_map_liftW] at hc
      exact ⟨β, b, rfl, by simpa using hne,
        fun u hu => Lift_liftW.mp (hγ (liftW u) (List.mem_map_of_mem hu)), hc⟩
    | [Letter.lit _ _], e => simp [liftW, Letter.lift] at e
    | [Letter.box _], e => simp [liftW, Letter.lift] at e
    | [], e => simp [liftW] at e
    | _ :: _ :: _, e => simp [liftW] at e
  · rintro h _ ⟨w, hw, rfl⟩
    obtain ⟨β, b, rfl, hne, hβ, hb⟩ := h w hw
    refine ⟨β.map liftW, liftW b, liftW_arr β b, by simpa using hne, ?_, ?_⟩
    · intro u hu
      obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
      exact Lift_liftW.mpr (hβ u0 hu0)
    · rw [ofList_map_liftW]; exact hb

/-- A function of type `(x :: A) -> B x`, given `X`, answers with things of type
`B (lift X)`. For one value `x` that is `B` of the type of `x`. -/
theorem pi_sound {F A : Lang α} {B : Lang α → Lang α}
    (hB : ∀ S S', within S S' → within (B S) (B S')) (h : ofType F (piV A B)) (X : Lang α) :
    ofType (App F X) (B (Lift X)) := by
  rintro _ ⟨b, ⟨β, hF, hX⟩, rfl⟩
  obtain ⟨β', b', e, _, _, hb⟩ := ofType_piV.mp h _ hF
  simp at e
  obtain ⟨rfl, rfl⟩ := e
  exact hB _ _ (Lift_mono fun u hu => hX u hu) _ hb

theorem graph_ofType_piV {D A : Lang α} {φ B : Lang α → Lang α} (hD : within D A)
    (hφ : ∀ β : List (Word α), β ≠ [] → (∀ u ∈ β, D (liftW u)) →
      ofType (φ (ofList β)) (B (Lift (ofList β)))) :
    ofType (graph D φ) (piV A B) := by
  refine ofType_piV.mpr ?_
  rintro _ ⟨β, b, rfl, hne, hβ, hb⟩
  exact ⟨β, b, rfl, hne, fun u hu => hD _ (hβ u hu), hφ β hne hβ (liftW b) ⟨b, hb, rfl⟩⟩

theorem ofType_arrowV {F A B : Lang α} :
    ofType F (arrowV A B) ↔
      ∀ w, F w → ∃ β b, w = [Letter.arr β b] ∧ β ≠ [] ∧ (∀ u ∈ β, A (liftW u)) ∧
        B (liftW b) :=
  ofType_piV

/-- A function of type `A -> B` answers with things of type `B`, whatever it is given. -/
theorem arrowV_sound {F A B : Lang α} (h : ofType F (arrowV A B)) (X : Lang α) :
    ofType (App F X) B :=
  pi_sound (B := fun _ => B) (fun _ _ _ => within_refl _) h X

/-- The arrow grows with both of its sides: `->` keeps the law. -/
theorem arrowV_mono {A B A' B' : Lang α} (hA : within A A') (hB : within B B') :
    within (arrowV A B) (arrowV A' B') := by
  rintro _ ⟨β, b, rfl, hne, hβ, hb⟩
  exact ⟨β, b, rfl, hne, fun u hu => Lift_mono hA _ (hβ u hu), hB b hb⟩

/-- A sum of functions has an arrow type exactly when each alternative has it. -/
theorem sum_ofType_arrowV {F G A B : Lang α} :
    ofType (sum F G) (arrowV A B) ↔ ofType F (arrowV A B) ∧ ofType G (arrowV A B) :=
  ofType_sum

/-- `F :: A -> B` says: `dom F` is within `A` and `cod F` is within `B`. -/
theorem arrow_iff_dom_cod {F A B : Lang α} (hF : ∀ t, F t → ∃ β b, t = [Letter.arr β b])
    (sF : StrictF F) : ofType F (arrowV A B) ↔ within (dom F) A ∧ within (cod F) B := by
  constructor
  · intro h
    have h' := ofType_arrowV.mp h
    constructor
    · rintro _ ⟨t, qs, r, u, ht, hs, hu, rfl⟩
      obtain ⟨β, b, rfl, _, hβ, _⟩ := h' t ht
      rw [steps_one] at hs
      simp at hs
      obtain ⟨rfl, -⟩ := hs
      exact hβ u (mem_prodList_one.mp hu)
    · rintro _ ⟨t, qs, r, ht, hs, rfl⟩
      obtain ⟨β, b, rfl, _, _, hb⟩ := h' t ht
      rw [steps_one] at hs
      simp at hs
      obtain ⟨-, rfl⟩ := hs
      exact hb
  · rintro ⟨hd, hc⟩
    refine ofType_arrowV.mpr fun w hw => ?_
    obtain ⟨β, b, rfl⟩ := hF w hw
    exact ⟨β, b, rfl, sF β b hw,
      fun u hu => hd _ ⟨_, [β], b, u, hw, steps_one β b, mem_prodList_one.mpr hu, rfl⟩,
      hc _ ⟨_, [β], b, hw, steps_one β b, rfl⟩⟩

/-! ## 12. Generic over levels -/

/-- A function that holds the lift of each of its steps: it does on types what it does on
values. -/
def LevelGeneric (F : Lang α) : Prop := within (Lift F) F

/-- Such a function can be called with a type directly, and that checks the call. -/
theorem generic_check {F : Lang α} (hF : LevelGeneric F) {X T : Lang α} (h : ofType X T) :
    ofType (Apply F X) (Apply F T) := by
  unfold ofType; rw [Lift_Apply]; exact Apply_mono hF h

/-- Every term, on every level. -/
def everything : Lang α := fun _ => True

/-- `x => x` with no bound on `x` is generic over levels. -/
theorem id_generic : LevelGeneric (graph (everything : Lang α) fun x => x) := by
  rintro _ ⟨t, ⟨β, b, rfl, hne, _, hb⟩, rfl⟩
  rw [liftW_arr]
  exact ⟨β.map liftW, liftW b, rfl, by simpa using hne, fun _ _ => trivial,
    List.mem_map_of_mem hb⟩

/-! ## 13. The whole language -/

/-- A term. `var 0` is the parameter of the nearest `lam`; a free variable is a given. -/
inductive Term (α : Type u) : Type u where
  | var : Nat → Term α
  | const : Lang α → Term α
  | tup : Term α → Term α → Term α
  | sum : Term α → Term α → Term α
  | box : Term α → Term α
  | proj : Nat → Term α → Term α
  | get : α → Term α → Term α
  | lift : Term α → Term α
  | app : Term α → Term α → Term α
  | lam : Lang α → Term α → Term α

/-- What the variables stand for. -/
abbrev Env (α : Type u) := Nat → Lang α

def Env.cons (X : Lang α) (ρ : Env α) : Env α
  | 0 => X
  | n + 1 => ρ n

def Env.set (ρ : Env α) (i : Nat) (X : Lang α) : Env α := fun j => if j = i then X else ρ j

/-- The value of a term. -/
def Term.eval : Term α → Env α → Lang α
  | .var i, ρ => ρ i
  | .const c, _ => c
  | .tup a b, ρ => Nagelfluh.tup (a.eval ρ) (b.eval ρ)
  | .sum a b, ρ => Nagelfluh.sum (a.eval ρ) (b.eval ρ)
  | .box a, ρ => Nagelfluh.box (a.eval ρ)
  | .proj i a, ρ => Nagelfluh.proj i (a.eval ρ)
  | .get l a, ρ => Nagelfluh.get l (a.eval ρ)
  | .lift a, ρ => Lift (a.eval ρ)
  | .app f a, ρ => Apply (f.eval ρ) (a.eval ρ)
  | .lam D e, ρ => graph D (fun X => e.eval (Env.cons X ρ))

/-- The law, for the whole language: bigger things for the variables, bigger value. A
function value grows too. -/
theorem Term.mono : ∀ (e : Term α) {ρ ρ' : Env α}, (∀ j, within (ρ j) (ρ' j)) →
    within (e.eval ρ) (e.eval ρ')
  | .var j, _, _, h => h j
  | .const _, _, _, _ => within_refl _
  | .tup a b, _, _, h => tup_within (a.mono h) (b.mono h)
  | .sum a b, _, _, h => sum_mono (a.mono h) (b.mono h)
  | .box a, _, _, h => box_mono (a.mono h)
  | .proj i a, _, _, h => proj_mono i (a.mono h)
  | .get l a, _, _, h => get_mono l (a.mono h)
  | .lift a, _, _, h => Lift_mono (a.mono h)
  | .app f a, _, _, h => Apply_mono (f.mono h) (a.mono h)
  | .lam _ e, _, _, h => graph_mono fun _ => e.mono fun j => by
      cases j with
      | zero => exact within_refl _
      | succ j => exact h j

theorem Env.cons_set (Y X : Lang α) (ρ : Env α) (i : Nat) :
    Env.cons Y (ρ.set i X) = (Env.cons Y ρ).set (i + 1) X := by
  funext j
  cases j with
  | zero => simp [Env.cons, Env.set]
  | succ j => simp [Env.cons, Env.set]

theorem Env.cons_eq_set (X : Lang α) (ρ : Env α) :
    Env.cons X ρ = (Env.cons zero ρ).set 0 X := by
  funext j
  cases j with
  | zero => simp [Env.cons, Env.set]
  | succ j => simp [Env.cons, Env.set]

/-- Every term is settled by finite parts of each of its variables. This is what makes a
function a value: its steps say everything about it. -/
theorem Term.cont : ∀ (e : Term α) (ρ : Env α) (i : Nat), Cont (fun X => e.eval (ρ.set i X))
  | .var j, ρ, i => by
    by_cases h : j = i
    · have : (fun X : Lang α => (Term.var j).eval (ρ.set i X)) = fun X => X := by
        funext X; simp [Term.eval, Env.set, h]
      rw [this]; exact Cont_id
    · have : (fun X : Lang α => (Term.var j).eval (ρ.set i X)) = fun _ => ρ j := by
        funext X; simp [Term.eval, Env.set, h]
      rw [this]; exact Cont_const _
  | .const c, _, _ => Cont_const c
  | .tup a b, ρ, i => Cont_tup (a.cont ρ i) (b.cont ρ i)
  | .sum a b, ρ, i => Cont_sum (a.cont ρ i) (b.cont ρ i)
  | .box a, ρ, i => Cont_lin (a.cont ρ i) Lin_box
  | .proj k a, ρ, i => Cont_lin (a.cont ρ i) (Lin_proj k)
  | .get l a, ρ, i => Cont_lin (a.cont ρ i) (Lin_get l)
  | .lift a, ρ, i => Cont_lin (a.cont ρ i) Lin_Lift
  | .app f a, ρ, i => Cont_apply (f.cont ρ i) (a.cont ρ i)
  | .lam D e, ρ, i => by
    have h : ∀ Y, Cont (fun X => e.eval (Env.cons Y (ρ.set i X))) := fun Y => by
      have : (fun X => e.eval (Env.cons Y (ρ.set i X)))
          = fun X => e.eval ((Env.cons Y ρ).set (i + 1) X) := by
        funext X; rw [Env.cons_set]
      rw [this]; exact e.cont (Env.cons Y ρ) (i + 1)
    exact Cont_graph D (Φ := fun X Y => e.eval (Env.cons Y (ρ.set i X))) h

theorem Term.cont_body (e : Term α) (ρ : Env α) : Cont (fun X => e.eval (Env.cons X ρ)) := by
  have : (fun X => e.eval (Env.cons X ρ)) = fun X => e.eval ((Env.cons zero ρ).set 0 X) := by
    funext X; rw [Env.cons_eq_set]
  rw [this]; exact e.cont _ 0

/-- Applying `(x :: D) => e` gives the body with `x` standing for the whole part of the
argument that fits `D`, when there is such a part. Holds for every term, with functions
passed and returned freely. -/
theorem Term.beta (D : Lang α) (e a : Term α) (ρ : Env α) :
    (Term.app (.lam D e) a).eval ρ
      = fun b => (∃ u, a.eval ρ u ∧ D (liftW u)) ∧
          e.eval (Env.cons (fun u => a.eval ρ u ∧ D (liftW u)) ρ) b := by
  show Apply (graph D fun X => e.eval (Env.cons X ρ)) (a.eval ρ) = _
  rw [Apply_one (graph_single _ _)]
  exact App_graph (e.cont_body ρ) D (a.eval ρ)

/-- The whole argument fits the domain: nothing is dropped, the parameter stands for all of
it. -/
theorem Term.beta_fits (D : Lang α) (e a : Term α) (ρ : Env α)
    (h : within (a.eval ρ) (unlift D)) :
    (Term.app (.lam D e) a).eval ρ
      = fun b => (∃ u, a.eval ρ u) ∧ e.eval (Env.cons (a.eval ρ) ρ) b := by
  have e1 : (fun u => a.eval ρ u ∧ D (liftW u)) = a.eval ρ :=
    funext fun u => propext ⟨fun h' => h'.1, fun h' => ⟨h', h u h'⟩⟩
  rw [Term.beta, e1]

/-- Nothing of the argument fits the domain: the result is `!`. -/
theorem Term.beta_none (D : Lang α) (e a : Term α) (ρ : Env α)
    (h : ∀ u, a.eval ρ u → ¬ D (liftW u)) : (Term.app (.lam D e) a).eval ρ = zero := by
  rw [Term.beta]
  ext b; constructor
  · rintro ⟨⟨u, hu, hd⟩, _⟩; exact h u hu hd
  · intro h'; exact h'.elim

/-- A function that answers with a function: `((x :: D) => (y :: E) => (x, y)) a b` is the
tuple of the two parts that fit. -/
theorem curry_example (D E : Lang α) (a b : Term α) (ρ : Env α) :
    (Term.app (.app (.lam D (.lam E (.tup (.var 1) (.var 0)))) a) b).eval ρ
      = tup (fun u => a.eval ρ u ∧ D (liftW u)) (fun u => b.eval ρ u ∧ E (liftW u)) := by
  have h1 := Term.beta D (.lam E (.tup (.var 1) (.var 0))) a ρ
  have h2 : Apply ((Term.lam E (.tup (.var 1) (.var 0))).eval
        (Env.cons (fun u => a.eval ρ u ∧ D (liftW u)) ρ)) (b.eval ρ)
      = fun r => (∃ v, b.eval ρ v ∧ E (liftW v)) ∧
          tup (fun u => a.eval ρ u ∧ D (liftW u)) (fun v => b.eval ρ v ∧ E (liftW v)) r := by
    show Apply (graph E _) (b.eval ρ) = _
    rw [Apply_one (graph_single _ _)]
    exact App_graph (Term.cont_body (.tup (.var 1) (.var 0)) _) E (b.eval ρ)
  show Apply ((Term.app (.lam D (.lam E (.tup (.var 1) (.var 0)))) a).eval ρ) (b.eval ρ) = _
  rw [h1, Apply_guard, h2]
  ext r; constructor
  · rintro ⟨_, _, h⟩; exact h
  · intro h
    have h' := h
    obtain ⟨u, v, hu, hv, _⟩ := h'
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, h⟩

/-- A type whose tuples are all one level above something. -/
def Liftable (D : Lang α) : Prop := ∀ w, D w → ∃ u, w = liftW u

/-- Every `lam` in the term has a proper type as its domain. -/
def Term.Typed : Term α → Prop
  | .var _ => True
  | .const _ => True
  | .tup a b => a.Typed ∧ b.Typed
  | .sum a b => a.Typed ∧ b.Typed
  | .box a => a.Typed
  | .proj _ a => a.Typed
  | .get _ a => a.Typed
  | .lift a => a.Typed
  | .app f a => f.Typed ∧ a.Typed
  | .lam D e => Liftable D ∧ e.Typed

/-- A term, one level up: `lift ((x :: D) => e) = (x :: lift D) => lift e`. -/
def Term.up : Term α → Term α
  | .var i => .var i
  | .const c => .const (Lift c)
  | .tup a b => .tup a.up b.up
  | .sum a b => .sum a.up b.up
  | .box a => .box a.up
  | .proj i a => .proj i a.up
  | .get l a => .get l a.up
  | .lift a => .lift a.up
  | .app f a => .app f.up a.up
  | .lam D e => .lam (Lift D) e.up

def Env.up (ρ : Env α) : Env α := fun j => Lift (ρ j)

theorem Env.up_cons (X : Lang α) (ρ : Env α) :
    Env.up (Env.cons X ρ) = Env.cons (Lift X) (Env.up ρ) := by
  funext j
  cases j with
  | zero => rfl
  | succ j => rfl

theorem exists_lift_list : ∀ γ : List (Word α), (∀ u' ∈ γ, ∃ u, u' = liftW u) →
    ∃ β : List (Word α), γ = β.map liftW
  | [], _ => ⟨[], rfl⟩
  | u' :: γ, h => by
    obtain ⟨u, rfl⟩ := h u' (by simp)
    obtain ⟨β, rfl⟩ := exists_lift_list γ (fun v hv => h v (by simp [hv]))
    exact ⟨u :: β, rfl⟩

theorem Lift_graph {D : Lang α} (hD : Liftable D) {φ φ' : Lang α → Lang α}
    (h : ∀ X, φ' (Lift X) = Lift (φ X)) : graph (Lift D) φ' = Lift (graph D φ) := by
  ext w; constructor
  · rintro ⟨γ, c, rfl, hne, hγ, hc⟩
    have hγ' : ∀ u' ∈ γ, D u' := fun u' hu' => Lift_liftW.mp (hγ u' hu')
    obtain ⟨β, rfl⟩ := exists_lift_list γ (fun u' hu' => hD u' (hγ' u' hu'))
    rw [ofList_map_liftW, h] at hc
    obtain ⟨b, hb, rfl⟩ := hc
    exact ⟨[Letter.arr β b], ⟨β, b, rfl, by simpa using hne,
      fun u hu => hγ' _ (List.mem_map_of_mem hu), hb⟩, (liftW_arr β b).symm⟩
  · rintro ⟨_, ⟨β, b, rfl, hne, hβ, hb⟩, rfl⟩
    rw [liftW_arr]
    refine ⟨β.map liftW, liftW b, rfl, by simpa using hne, ?_, ?_⟩
    · intro u' hu'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
      exact Lift_liftW.mpr (hβ u hu)
    · rw [ofList_map_liftW, h]; exact ⟨b, hb, rfl⟩

/-- `lift` goes straight through every term, functions as values included. -/
theorem Term.eval_up : ∀ (e : Term α), e.Typed → ∀ ρ : Env α,
    e.up.eval (Env.up ρ) = Lift (e.eval ρ)
  | .var _, _, _ => rfl
  | .const _, _, _ => rfl
  | .tup a b, t, ρ => by
    show Nagelfluh.tup (a.up.eval (Env.up ρ)) (b.up.eval (Env.up ρ)) = _
    rw [a.eval_up t.1, b.eval_up t.2, ← Lift_tup]; rfl
  | .sum a b, t, ρ => by
    show Nagelfluh.sum (a.up.eval (Env.up ρ)) (b.up.eval (Env.up ρ)) = _
    rw [a.eval_up t.1, b.eval_up t.2, ← Lift_sum]; rfl
  | .box a, t, ρ => by
    show Nagelfluh.box (a.up.eval (Env.up ρ)) = _
    rw [a.eval_up t, ← Lift_box]; rfl
  | .proj i a, t, ρ => by
    show Nagelfluh.proj i (a.up.eval (Env.up ρ)) = _
    rw [a.eval_up t, ← Lift_proj]; rfl
  | .get l a, t, ρ => by
    show Nagelfluh.get l (a.up.eval (Env.up ρ)) = _
    rw [a.eval_up t, ← Lift_get]; rfl
  | .lift a, t, ρ => by
    show Lift (a.up.eval (Env.up ρ)) = _
    rw [a.eval_up t]; rfl
  | .app f a, t, ρ => by
    show Apply (f.up.eval (Env.up ρ)) (a.up.eval (Env.up ρ)) = _
    rw [f.eval_up t.1, a.eval_up t.2, ← Lift_Apply]; rfl
  | .lam D e, t, ρ => by
    show graph (Lift D) (fun X => e.up.eval (Env.cons X (Env.up ρ)))
      = Lift (graph D fun X => e.eval (Env.cons X ρ))
    exact Lift_graph t.1 (fun X => by rw [← Env.up_cons]; exact e.eval_up t.2 _)

theorem Lift_graph_within {D : Lang α} {φ φ' : Lang α → Lang α}
    (h : ∀ X, within (Lift (φ X)) (φ' (Lift X))) :
    within (Lift (graph D φ)) (graph (Lift D) φ') := by
  rintro _ ⟨_, ⟨β, b, rfl, hne, hβ, hb⟩, rfl⟩
  rw [liftW_arr]
  refine ⟨β.map liftW, liftW b, rfl, by simpa using hne, ?_, ?_⟩
  · intro u' hu'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
    exact Lift_liftW.mpr (hβ u hu)
  · rw [ofList_map_liftW]; exact h _ _ ⟨b, hb, rfl⟩

/-- For every term, the lift of its value is within its value one level up. -/
theorem Term.up_within : ∀ (e : Term α) (ρ : Env α),
    within (Lift (e.eval ρ)) (e.up.eval (Env.up ρ))
  | .var _, _ => within_refl _
  | .const _, _ => within_refl _
  | .tup a b, ρ => by
    show within (Lift (Nagelfluh.tup (a.eval ρ) (b.eval ρ)))
      (Nagelfluh.tup (a.up.eval (Env.up ρ)) (b.up.eval (Env.up ρ)))
    rw [Lift_tup]; exact tup_within (a.up_within ρ) (b.up_within ρ)
  | .sum a b, ρ => by
    show within (Lift (Nagelfluh.sum (a.eval ρ) (b.eval ρ)))
      (Nagelfluh.sum (a.up.eval (Env.up ρ)) (b.up.eval (Env.up ρ)))
    rw [Lift_sum]; exact sum_mono (a.up_within ρ) (b.up_within ρ)
  | .box a, ρ => by
    show within (Lift (Nagelfluh.box (a.eval ρ))) (Nagelfluh.box (a.up.eval (Env.up ρ)))
    rw [Lift_box]; exact box_mono (a.up_within ρ)
  | .proj i a, ρ => by
    show within (Lift (Nagelfluh.proj i (a.eval ρ))) (Nagelfluh.proj i (a.up.eval (Env.up ρ)))
    rw [Lift_proj]; exact proj_mono i (a.up_within ρ)
  | .get l a, ρ => by
    show within (Lift (Nagelfluh.get l (a.eval ρ))) (Nagelfluh.get l (a.up.eval (Env.up ρ)))
    rw [Lift_get]; exact get_mono l (a.up_within ρ)
  | .lift a, ρ => Lift_mono (a.up_within ρ)
  | .app f a, ρ => by
    show within (Lift (Apply (f.eval ρ) (a.eval ρ)))
      (Apply (f.up.eval (Env.up ρ)) (a.up.eval (Env.up ρ)))
    rw [Lift_Apply]; exact Apply_mono (f.up_within ρ) (a.up_within ρ)
  | .lam D e, ρ => by
    show within (Lift (graph D fun X => e.eval (Env.cons X ρ)))
      (graph (Lift D) fun X => e.up.eval (Env.cons X (Env.up ρ)))
    exact Lift_graph_within fun X => by rw [← Env.up_cons]; exact e.up_within _

/-- Checking a whole program. Its free variables are its givens. Put the type of each given
where its value goes and evaluate one level up: whatever values are supplied, the program's
value has the type that comes out. Holds for every term. -/
theorem Term.check (e : Term α) {ρ Γ : Env α} (h : ∀ j, ofType (ρ j) (Γ j)) :
    ofType (e.eval ρ) (e.up.eval Γ) :=
  within_trans (e.up_within ρ) (e.up.mono h)

/-- `((x :: D) => (x, x)) a`: both places hold the whole part of `a` that fits, so a sum in
the argument gives every pair, the mixed ones too. -/
theorem dup_eval (D : Lang α) (a : Term α) (ρ : Env α) :
    (Term.app (.lam D (.tup (.var 0) (.var 0))) a).eval ρ
      = tup (fun u => a.eval ρ u ∧ D (liftW u)) (fun u => a.eval ρ u ∧ D (liftW u)) := by
  rw [Term.beta]
  ext r; constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    have h' := h
    obtain ⟨u, v, hu, _, _⟩ := h'
    exact ⟨⟨u, hu⟩, h⟩

/-- A term built only from things that hold their own lift. -/
def Term.Generic : Term α → Prop
  | .var _ => True
  | .const c => within (Lift c) c
  | .tup a b => a.Generic ∧ b.Generic
  | .sum a b => a.Generic ∧ b.Generic
  | .box a => a.Generic
  | .proj _ a => a.Generic
  | .get _ a => a.Generic
  | .lift a => a.Generic
  | .app f a => f.Generic ∧ a.Generic
  | .lam D e => within (Lift D) D ∧ e.Generic

/-- For such a term the lift law reads: the lift of its value is within its own value, with
the variables lifted. -/
theorem Term.generic_within : ∀ (e : Term α), e.Generic → ∀ {ρ ρ' : Env α},
    (∀ j, within (Lift (ρ j)) (ρ' j)) → within (Lift (e.eval ρ)) (e.eval ρ')
  | .var j, _, _, _, h => h j
  | .const _, g, _, _, _ => g
  | .tup a b, g, ρ, ρ', h => by
    show within (Lift (Nagelfluh.tup (a.eval ρ) (b.eval ρ)))
      (Nagelfluh.tup (a.eval ρ') (b.eval ρ'))
    rw [Lift_tup]; exact tup_within (a.generic_within g.1 h) (b.generic_within g.2 h)
  | .sum a b, g, ρ, ρ', h => by
    show within (Lift (Nagelfluh.sum (a.eval ρ) (b.eval ρ)))
      (Nagelfluh.sum (a.eval ρ') (b.eval ρ'))
    rw [Lift_sum]; exact sum_mono (a.generic_within g.1 h) (b.generic_within g.2 h)
  | .box a, g, ρ, ρ', h => by
    show within (Lift (Nagelfluh.box (a.eval ρ))) (Nagelfluh.box (a.eval ρ'))
    rw [Lift_box]; exact box_mono (a.generic_within g h)
  | .proj i a, g, ρ, ρ', h => by
    show within (Lift (Nagelfluh.proj i (a.eval ρ))) (Nagelfluh.proj i (a.eval ρ'))
    rw [Lift_proj]; exact proj_mono i (a.generic_within g h)
  | .get l a, g, ρ, ρ', h => by
    show within (Lift (Nagelfluh.get l (a.eval ρ))) (Nagelfluh.get l (a.eval ρ'))
    rw [Lift_get]; exact get_mono l (a.generic_within g h)
  | .lift a, g, _, _, h => Lift_mono (a.generic_within g h)
  | .app f a, g, ρ, ρ', h => by
    show within (Lift (Apply (f.eval ρ) (a.eval ρ))) (Apply (f.eval ρ') (a.eval ρ'))
    rw [Lift_Apply]; exact Apply_mono (f.generic_within g.1 h) (a.generic_within g.2 h)
  | .lam D e, g, ρ, ρ', h => by
    show within (Lift (graph D fun X => e.eval (Env.cons X ρ)))
      (graph D fun X => e.eval (Env.cons X ρ'))
    rintro _ ⟨_, ⟨β, b, rfl, hne, hβ, hb⟩, rfl⟩
    rw [liftW_arr]
    refine ⟨β.map liftW, liftW b, rfl, by simpa using hne, ?_, ?_⟩
    · intro u' hu'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
      exact g.1 _ ⟨liftW u, hβ u hu, rfl⟩
    · rw [ofList_map_liftW]
      refine e.generic_within g.2 (ρ := Env.cons (ofList β) ρ) (fun j => ?_) _ ⟨b, hb, rfl⟩
      cases j with
      | zero => exact within_refl _
      | succ j => exact h j

/-- A closed term of that kind is generic over levels. -/
theorem Term.levelGeneric (e : Term α) (g : e.Generic) :
    LevelGeneric (e.eval fun _ => (zero : Lang α)) :=
  e.generic_within g fun _ => by rw [Lift_zero]; exact within_refl _

end Nagelfluh
