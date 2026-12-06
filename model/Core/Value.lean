/-!
# Values

A term of nagelfluh means a set of tuples, and a tuple is a flat sequence of atoms. This file
has the atoms, the sets, and the ways to build a set that need nothing else.

| written | here | its tuples |
|---|---|---|
| `!` | `nothing` | none |
| `()` | `unit` | the empty tuple only |
| `a \| b` | `a ⊔ b` | those of `a` and those of `b` |
| `a & b` | `a ⊓ b` | those in both |
| `a, b` | `a ⋅ b` | every `u ++ v` with `u` from `a` and `v` from `b` |
| `a within b` | `a ⊑ b` | every tuple of `a` is one of `b` |

For a value `a` and a tuple `w`, `a w` reads "`w` is in `a`".

SPEC sections 1 to 4.
-/

namespace Nagelfluh

universe u
variable {α : Type u}

/-! ## Atoms, tuples, values -/

/-- An atom, over names of type `α` [1.1]. -/
inductive Atom (α : Type u) : Type u where
  /-- `x@n`: a name at a level. Levels are integers, so every level has one below it. -/
  | leaf (name : α) (level : Int)
  /-- `{w}`, or `l: w` with a label. The label belongs to the box and has no level. -/
  | box (label : Option α) (content : List (Atom α))
  /-- `[u₁ .. uₖ] => b`, one step of a function: given all the inputs, `b` is an answer. -/
  | step (inputs : List (List (Atom α))) (output : List (Atom α))

/-- A flat tuple of atoms [1.2]. -/
abbrev Tuple (α : Type u) := List (Atom α)

/-- What a term means: a set of tuples [1.3]. -/
def Value (α : Type u) := Tuple α → Prop

/-- Two values with the same tuples are equal [1.4]. -/
@[ext] theorem Value.ext {a b : Value α} (h : ∀ w, a w ↔ b w) : a = b :=
  funext fun w => propext (h w)

/-- `!` [1.5] -/
def nothing : Value α := fun _ => False

/-- `()` [1.6] -/
def unit : Value α := fun w => w = []

/-- `a | b` [1.7] -/
def sum (a b : Value α) : Value α := fun w => a w ∨ b w

/-- `a & b` [1.8] -/
def meet (a b : Value α) : Value α := fun w => a w ∧ b w

/-- `a, b` [1.9] -/
def tuple (a b : Value α) : Value α := fun w => ∃ u v, a u ∧ b v ∧ w = u ++ v

/-- The value with the one tuple `w` [1.11]. -/
def single (w : Tuple α) : Value α := fun v => v = w

/-- The value with the tuples of a list: a finite value [1.11]. -/
def ofList (β : List (Tuple α)) : Value α := fun u => u ∈ β

/-- `a within b` [1.10] -/
def within (a b : Value α) : Prop := ∀ w, a w → b w

@[inherit_doc] infixl:65 " ⊔ " => sum
@[inherit_doc] infixl:70 " ⊓ " => meet
@[inherit_doc] infixl:75 " ⋅ " => tuple
@[inherit_doc] infix:50 " ⊑ " => within

/-- `a` has a tuple: it is not `!` [1.11]. -/
def Inhabited (a : Value α) : Prop := ∃ w, a w

/-! ## Tuples and sums: a semiring -/

/-- `(a, b), c = a, (b, c)` [2.1] -/
theorem tuple_assoc (a b c : Value α) : (a ⋅ b) ⋅ c = a ⋅ (b ⋅ c) := by
  ext w; constructor
  · rintro ⟨_, x, ⟨u, v, hu, hv, rfl⟩, hx, rfl⟩
    exact ⟨u, v ++ x, hu, ⟨v, x, hv, hx, rfl⟩, by simp⟩
  · rintro ⟨u, _, hu, ⟨v, x, hv, hx, rfl⟩, rfl⟩
    exact ⟨u ++ v, x, ⟨u, v, hu, hv, rfl⟩, hx, by simp⟩

/-- `a, () = a` [2.2] -/
theorem tuple_unit (a : Value α) : a ⋅ unit = a := by
  ext w; constructor
  · rintro ⟨u, v, hu, hv, rfl⟩; cases hv; simpa using hu
  · intro h; exact ⟨w, [], h, rfl, by simp⟩

/-- `(), a = a` [2.2] -/
theorem unit_tuple (a : Value α) : unit ⋅ a = a := by
  ext w; constructor
  · rintro ⟨u, v, hu, hv, rfl⟩; cases hu; simpa using hv
  · intro h; exact ⟨[], w, rfl, h, by simp⟩

/-- `a, ! = !` [2.3] -/
theorem tuple_nothing (a : Value α) : a ⋅ nothing = nothing := by
  ext w; constructor
  · rintro ⟨_, _, _, hv, _⟩; exact hv
  · intro h; exact h.elim

/-- `!, a = !` [2.3] -/
theorem nothing_tuple (a : Value α) : nothing ⋅ a = nothing := by
  ext w; constructor
  · rintro ⟨_, _, hu, _, _⟩; exact hu
  · intro h; exact h.elim

/-- `(a | b) | c = a | (b | c)` [2.4] -/
theorem sum_assoc (a b c : Value α) : (a ⊔ b) ⊔ c = a ⊔ (b ⊔ c) := by
  ext w; exact or_assoc

/-- `a | b = b | a` [2.5] -/
theorem sum_comm (a b : Value α) : a ⊔ b = b ⊔ a := by
  ext w; exact or_comm

/-- `a | ! = a` [2.6] -/
theorem sum_nothing (a : Value α) : a ⊔ nothing = a := by
  ext w; exact iff_of_eq (or_false _)

/-- `a | a = a` [2.6] -/
theorem sum_idem (a : Value α) : a ⊔ a = a := by
  ext w; exact or_self_iff

/-- `a, (b | c) = (a, b) | (a, c)` [2.7] -/
theorem tuple_sum (a b c : Value α) : a ⋅ (b ⊔ c) = a ⋅ b ⊔ a ⋅ c := by
  ext w; constructor
  · rintro ⟨u, v, hu, hv | hv, rfl⟩
    · exact Or.inl ⟨u, v, hu, hv, rfl⟩
    · exact Or.inr ⟨u, v, hu, hv, rfl⟩
  · rintro (⟨u, v, hu, hv, rfl⟩ | ⟨u, v, hu, hv, rfl⟩)
    · exact ⟨u, v, hu, Or.inl hv, rfl⟩
    · exact ⟨u, v, hu, Or.inr hv, rfl⟩

/-- `(a | b), c = (a, c) | (b, c)` [2.8] -/
theorem sum_tuple (a b c : Value α) : (a ⊔ b) ⋅ c = a ⋅ c ⊔ b ⋅ c := by
  ext w; constructor
  · rintro ⟨u, v, hu | hu, hv, rfl⟩
    · exact Or.inl ⟨u, v, hu, hv, rfl⟩
    · exact Or.inr ⟨u, v, hu, hv, rfl⟩
  · rintro (⟨u, v, hu, hv, rfl⟩ | ⟨u, v, hu, hv, rfl⟩)
    · exact ⟨u, v, Or.inl hu, hv, rfl⟩
    · exact ⟨u, v, Or.inr hu, hv, rfl⟩

/-! ## Within: an order -/

/-- `a within b` exactly when `a | b = b` [3.1] -/
theorem within_iff_sum (a b : Value α) : a ⊑ b ↔ a ⊔ b = b := by
  constructor
  · intro h; ext w; exact ⟨fun hw => hw.elim (h w) id, Or.inr⟩
  · intro h w hw; rw [← h]; exact Or.inl hw

/-- `a within a` [3.2] -/
theorem within_refl (a : Value α) : a ⊑ a := fun _ h => h

/-- [3.3] -/
theorem within_trans {a b c : Value α} (h₁ : a ⊑ b) (h₂ : b ⊑ c) : a ⊑ c :=
  fun w h => h₂ w (h₁ w h)

/-- [3.4] -/
theorem within_antisymm {a b : Value α} (h₁ : a ⊑ b) (h₂ : b ⊑ a) : a = b := by
  ext w; exact ⟨h₁ w, h₂ w⟩

/-- `! within a` [3.5] -/
theorem nothing_within (a : Value α) : nothing ⊑ a := fun _ h => h.elim

/-- `a within a | b` [3.6] -/
theorem within_sum_left (a b : Value α) : a ⊑ a ⊔ b := fun _ h => Or.inl h

/-- `b within a | b` [3.6] -/
theorem within_sum_right (a b : Value α) : b ⊑ a ⊔ b := fun _ h => Or.inr h

/-- `a | b within c` exactly when both are [3.7] -/
theorem sum_within {a b c : Value α} : a ⊔ b ⊑ c ↔ a ⊑ c ∧ b ⊑ c :=
  ⟨fun h => ⟨fun w hw => h w (Or.inl hw), fun w hw => h w (Or.inr hw)⟩,
    fun h w hw => hw.elim (h.1 w) (h.2 w)⟩

/-- Bigger parts, bigger tuple [3.8] -/
theorem tuple_mono {a b A B : Value α} (ha : a ⊑ A) (hb : b ⊑ B) : a ⋅ b ⊑ A ⋅ B := by
  rintro w ⟨u, v, hu, hv, rfl⟩; exact ⟨u, v, ha u hu, hb v hv, rfl⟩

/-- Bigger parts, bigger sum [3.9] -/
theorem sum_mono {a b A B : Value α} (ha : a ⊑ A) (hb : b ⊑ B) : a ⊔ b ⊑ A ⊔ B :=
  fun w hw => hw.elim (fun h => Or.inl (ha w h)) (fun h => Or.inr (hb w h))

/-! ## Meet -/

/-- [4.1] -/
theorem meet_comm (a b : Value α) : a ⊓ b = b ⊓ a := by
  ext w; exact and_comm

/-- [4.2] -/
theorem meet_assoc (a b c : Value α) : (a ⊓ b) ⊓ c = a ⊓ (b ⊓ c) := by
  ext w; exact and_assoc

/-- [4.3] -/
theorem meet_idem (a : Value α) : a ⊓ a = a := by
  ext w; exact and_self_iff

/-- [4.4] -/
theorem meet_nothing (a : Value α) : a ⊓ nothing = nothing := by
  ext w; exact iff_of_eq (and_false _)

/-- `a & (b | c) = (a & b) | (a & c)` [4.5] -/
theorem meet_sum (a b c : Value α) : a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := by
  ext w; exact and_or_left

/-- [4.6] -/
theorem meet_within_left (a b : Value α) : a ⊓ b ⊑ a := fun _ h => h.1

/-- [4.6] -/
theorem meet_within_right (a b : Value α) : a ⊓ b ⊑ b := fun _ h => h.2

/-- `c within a & b` exactly when it is within both: the meet is the largest such value [4.7]. -/
theorem within_meet {a b c : Value α} : c ⊑ a ⊓ b ↔ c ⊑ a ∧ c ⊑ b :=
  ⟨fun h => ⟨fun w hw => (h w hw).1, fun w hw => (h w hw).2⟩,
    fun h w hw => ⟨h.1 w hw, h.2 w hw⟩⟩

/-- `a within b` exactly when `a & b = a` [4.8] -/
theorem within_iff_meet (a b : Value α) : a ⊑ b ↔ a ⊓ b = a := by
  constructor
  · intro h; ext w; exact ⟨fun hw => hw.1, fun hw => ⟨hw, h w hw⟩⟩
  · intro h w hw; rw [← h] at hw; exact hw.2

/-- [4.9] -/
theorem meet_mono {a b A B : Value α} (ha : a ⊑ A) (hb : b ⊑ B) : a ⊓ b ⊑ A ⊓ B :=
  fun w hw => ⟨ha w hw.1, hb w hw.2⟩

/-! ## Finite values -/

theorem ofList_within {β : List (Tuple α)} {a : Value α} : ofList β ⊑ a ↔ ∀ u ∈ β, a u :=
  Iff.rfl

theorem ofList_append_left (β γ : List (Tuple α)) : ofList β ⊑ ofList (β ++ γ) :=
  fun _ h => List.mem_append_left γ h

theorem ofList_append_right (β γ : List (Tuple α)) : ofList γ ⊑ ofList (β ++ γ) :=
  fun _ h => List.mem_append_right β h

/-- Two finite parts of `a` are together one finite part of `a`. -/
theorem ofList_append_within {β γ : List (Tuple α)} {a : Value α}
    (hβ : ofList β ⊑ a) (hγ : ofList γ ⊑ a) : ofList (β ++ γ) ⊑ a :=
  fun u hu => (List.mem_append.mp hu).elim (hβ u) (hγ u)

theorem ofList_nil_within (a : Value α) : ofList [] ⊑ a := fun _ h => nomatch h

theorem single_within {w : Tuple α} {a : Value α} : single w ⊑ a ↔ a w :=
  ⟨fun h => h w rfl, fun h _ hv => hv ▸ h⟩

/-- Two single tuples side by side are their join. -/
theorem single_tuple (u v : Tuple α) : single u ⋅ single v = single (u ++ v) := by
  ext w; constructor
  · rintro ⟨_, _, rfl, rfl, rfl⟩; rfl
  · intro h; exact ⟨u, v, rfl, rfl, h⟩

theorem ofList_singleton (w : Tuple α) : ofList [w] = single w := by
  ext v; simp [ofList, single]

end Nagelfluh
