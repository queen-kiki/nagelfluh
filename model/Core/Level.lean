import Core.Value

/-!
# Levels, `lift` and `::`

Every name sits at a level, an integer. `lift a` is `a` with every name one level up, at any
depth; `lower a` is `a` one level down. They undo each other, so moving the levels is a symmetry
of everything: no value is special for sitting at level 0.

A type is a value one level up:

| written | here | means |
|---|---|---|
| `lift a` | `lift a` | every tuple of `a`, one level up |
| | `lower a` | every tuple of `a`, one level down |
| `x@n` | `leaf x n` | the one-atom tuple `x@n` |
| `e :: T` | `e ∷ T` | `lift e ⊑ T` |

`e ∷ T` says the same as `e ⊑ lower T`: the values of type `T` are `lower T`. The part of an
argument `X` that fits a domain `D` is therefore `X ⊓ lower D`.

SPEC sections 5 and 6.
-/

namespace Nagelfluh

universe u
variable {α : Type u}

/-! ## Moving the levels of an atom -/

mutual
  /-- The atom with every level in it moved by `k`: in boxes, in the inputs and outputs of
  steps [5.2]. -/
  def Atom.shift (k : Int) : Atom α → Atom α
    | .leaf x n => .leaf x (n + k)
    | .box l w => .box l (shiftT k w)
    | .step β b => .step (shiftTs k β) (shiftT k b)
  /-- `Atom.shift` on every atom of a tuple [5.2]. -/
  def shiftT (k : Int) : Tuple α → Tuple α
    | [] => []
    | a :: w => a.shift k :: shiftT k w
  /-- `shiftT` on every tuple of a list. -/
  def shiftTs (k : Int) : List (Tuple α) → List (Tuple α)
    | [] => []
    | w :: β => shiftT k w :: shiftTs k β
end

theorem shiftT_eq_map (k : Int) : ∀ w : Tuple α, shiftT k w = w.map (Atom.shift k)
  | [] => rfl
  | a :: w => by simp [shiftT, shiftT_eq_map k w]

theorem shiftTs_eq_map (k : Int) : ∀ β : List (Tuple α), shiftTs k β = β.map (shiftT k)
  | [] => rfl
  | w :: β => by simp [shiftTs, shiftTs_eq_map k β]

theorem shiftT_append (k : Int) (u v : Tuple α) : shiftT k (u ++ v) = shiftT k u ++ shiftT k v := by
  simp [shiftT_eq_map]

mutual
  /-- Moving by `j` and then by `k` is moving by `j + k` [5.3]. -/
  theorem Atom.shift_shift (j k : Int) : ∀ a : Atom α, (a.shift j).shift k = a.shift (j + k)
    | .leaf x n => by simp [Atom.shift, Int.add_assoc]
    | .box l w => by simp [Atom.shift, shiftT_shiftT j k w]
    | .step β b => by simp [Atom.shift, shiftTs_shiftTs j k β, shiftT_shiftT j k b]
  theorem shiftT_shiftT (j k : Int) : ∀ w : Tuple α, shiftT k (shiftT j w) = shiftT (j + k) w
    | [] => rfl
    | a :: w => by simp [shiftT, Atom.shift_shift j k a, shiftT_shiftT j k w]
  theorem shiftTs_shiftTs (j k : Int) :
      ∀ β : List (Tuple α), shiftTs k (shiftTs j β) = shiftTs (j + k) β
    | [] => rfl
    | w :: β => by simp [shiftTs, shiftT_shiftT j k w, shiftTs_shiftTs j k β]
end

mutual
  /-- Moving by nothing changes nothing [5.3]. -/
  theorem Atom.shift_zero : ∀ a : Atom α, a.shift 0 = a
    | .leaf x n => by simp [Atom.shift]
    | .box l w => by simp [Atom.shift, shiftT_zero w]
    | .step β b => by simp [Atom.shift, shiftTs_zero β, shiftT_zero b]
  theorem shiftT_zero : ∀ w : Tuple α, shiftT 0 w = w
    | [] => rfl
    | a :: w => by simp [shiftT, Atom.shift_zero a, shiftT_zero w]
  theorem shiftTs_zero : ∀ β : List (Tuple α), shiftTs 0 β = β
    | [] => rfl
    | w :: β => by simp [shiftTs, shiftT_zero w, shiftTs_zero β]
end

/-- Moving by `k` and back changes nothing. -/
theorem Atom.shift_cancel (k : Int) (a : Atom α) : (a.shift k).shift (-k) = a := by
  rw [Atom.shift_shift, Int.add_right_neg, Atom.shift_zero]

theorem Atom.shift_cancel' (k : Int) (a : Atom α) : (a.shift (-k)).shift k = a := by
  rw [Atom.shift_shift, Int.add_left_neg, Atom.shift_zero]

/-! ## One level up, one level down -/

/-- The tuple one level up. -/
def liftT (w : Tuple α) : Tuple α := shiftT 1 w

/-- The tuple one level down. -/
def lowerT (w : Tuple α) : Tuple α := shiftT (-1) w

@[simp] theorem lowerT_liftT (w : Tuple α) : lowerT (liftT w) = w := by
  simp [liftT, lowerT, shiftT_shiftT, shiftT_zero]

@[simp] theorem liftT_lowerT (w : Tuple α) : liftT (lowerT w) = w := by
  simp [liftT, lowerT, shiftT_shiftT, shiftT_zero]

theorem liftT_eq_iff {u v : Tuple α} : liftT u = v ↔ u = lowerT v :=
  ⟨fun h => by rw [← h, lowerT_liftT], fun h => by rw [h, liftT_lowerT]⟩

theorem lowerT_eq_iff {u v : Tuple α} : lowerT u = v ↔ u = liftT v :=
  ⟨fun h => by rw [← h, liftT_lowerT], fun h => by rw [h, lowerT_liftT]⟩

/-- Lifting a tuple loses nothing [5.7]. -/
theorem liftT_inj {u v : Tuple α} (h : liftT u = liftT v) : u = v := by
  rw [liftT_eq_iff.mp h, lowerT_liftT]

@[simp] theorem liftT_nil : liftT ([] : Tuple α) = [] := rfl

@[simp] theorem lowerT_nil : lowerT ([] : Tuple α) = [] := rfl

theorem liftT_append (u v : Tuple α) : liftT (u ++ v) = liftT u ++ liftT v := shiftT_append 1 u v

theorem lowerT_append (u v : Tuple α) : lowerT (u ++ v) = lowerT u ++ lowerT v :=
  shiftT_append (-1) u v

theorem liftT_cons (a : Atom α) (w : Tuple α) : liftT (a :: w) = a.shift 1 :: liftT w := by
  simp [liftT, shiftT]

theorem liftT_leaf (x : α) (n : Int) : liftT [Atom.leaf x n] = [Atom.leaf x (n + 1)] := by
  simp [liftT, shiftT, Atom.shift]

theorem liftT_box (l : Option α) (w : Tuple α) : liftT [Atom.box l w] = [Atom.box l (liftT w)] := by
  simp [liftT, shiftT, Atom.shift]

theorem lowerT_box (l : Option α) (w : Tuple α) :
    lowerT [Atom.box l w] = [Atom.box l (lowerT w)] := by
  simp [lowerT, shiftT, Atom.shift]

theorem liftT_step (β : List (Tuple α)) (b : Tuple α) :
    liftT [Atom.step β b] = [Atom.step (β.map liftT) (liftT b)] := by
  simp only [liftT, shiftT, Atom.shift, shiftTs_eq_map]; rfl

theorem lowerT_step (β : List (Tuple α)) (b : Tuple α) :
    lowerT [Atom.step β b] = [Atom.step (β.map lowerT) (lowerT b)] := by
  simp only [lowerT, shiftT, Atom.shift, shiftTs_eq_map]; rfl

/-- An atom is in a lifted tuple when the atom one level down is in the tuple. -/
theorem mem_liftT {a : Atom α} {u : Tuple α} : a ∈ liftT u ↔ a.shift (-1) ∈ u := by
  rw [liftT, shiftT_eq_map, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [Atom.shift_cancel]; exact hx
  · intro h; exact ⟨_, h, Atom.shift_cancel' 1 a⟩

theorem getElem?_liftT (u : Tuple α) (i : Nat) : (liftT u)[i]? = u[i]?.map (Atom.shift 1) := by
  simp [liftT, shiftT_eq_map]

/-! ## `lift` and `lower` on values -/

/-- `lift a`: `w` is in it when `w` one level down is in `a` [5.4]. -/
def lift (a : Value α) : Value α := fun w => a (lowerT w)

/-- `lower a`: `w` is in it when `w` one level up is in `a` [5.5]. -/
def lower (a : Value α) : Value α := fun w => a (liftT w)

/-- The tuples of `lift a` are the tuples of `a`, lifted. -/
theorem lift_iff {a : Value α} {w : Tuple α} : lift a w ↔ ∃ u, a u ∧ w = liftT u :=
  ⟨fun h => ⟨lowerT w, h, (liftT_lowerT w).symm⟩, by rintro ⟨u, hu, rfl⟩; simpa [lift] using hu⟩

@[simp] theorem lift_liftT {a : Value α} {u : Tuple α} : lift a (liftT u) ↔ a u := by
  simp [lift]

@[simp] theorem lower_lowerT {a : Value α} {u : Tuple α} : lower a (lowerT u) ↔ a u := by
  simp [lower]

/-- `lower` undoes `lift` [5.6]. -/
@[simp] theorem lower_lift (a : Value α) : lower (lift a) = a := by
  ext w; simp [lift, lower]

/-- `lift` undoes `lower`: every value is the lift of a value [5.6]. -/
@[simp] theorem lift_lower (a : Value α) : lift (lower a) = a := by
  ext w; simp [lift, lower]

/-- `lift a ⊑ b` says the same as `a ⊑ lower b` [5.8]. -/
theorem lift_within_iff {a b : Value α} : lift a ⊑ b ↔ a ⊑ lower b := by
  constructor
  · intro h w hw; exact h (liftT w) (lift_liftT.mpr hw)
  · intro h w hw
    have := h (lowerT w) hw
    simpa [lower] using this

theorem lift_mono {a b : Value α} (h : a ⊑ b) : lift a ⊑ lift b := fun w hw => h (lowerT w) hw

theorem lower_mono {a b : Value α} (h : a ⊑ b) : lower a ⊑ lower b := fun w hw => h (liftT w) hw

/-- `lift a within lift b` exactly when `a within b` [5.9] -/
theorem lift_within {a b : Value α} : lift a ⊑ lift b ↔ a ⊑ b := by
  rw [lift_within_iff, lower_lift]

/-- `lift (a | b) = lift a | lift b` [5.10] -/
theorem lift_sum (a b : Value α) : lift (a ⊔ b) = lift a ⊔ lift b := rfl

/-- `lift (a & b) = lift a & lift b` [5.11] -/
theorem lift_meet (a b : Value α) : lift (a ⊓ b) = lift a ⊓ lift b := rfl

/-- `lift ! = !` [5.13] -/
theorem lift_nothing : lift (nothing : Value α) = nothing := rfl

/-- The lift of one tuple. -/
theorem lift_single (w : Tuple α) : lift (single w) = single (liftT w) := by
  ext v; exact lowerT_eq_iff

/-- `lift () = ()` [5.13] -/
theorem lift_unit : lift (unit : Value α) = unit := lift_single []

/-- `lift (a, b) = lift a, lift b` [5.12] -/
theorem lift_tuple (a b : Value α) : lift (a ⋅ b) = lift a ⋅ lift b := by
  ext w; constructor
  · rintro ⟨u, v, hu, hv, h⟩
    refine ⟨liftT u, liftT v, lift_liftT.mpr hu, lift_liftT.mpr hv, ?_⟩
    rw [← liftT_append, ← h, liftT_lowerT]
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact ⟨lowerT u, lowerT v, hu, hv, lowerT_append u v⟩

theorem lift_ofList (β : List (Tuple α)) : lift (ofList β) = ofList (β.map liftT) := by
  ext w; constructor
  · intro h; exact List.mem_map.mpr ⟨lowerT w, h, liftT_lowerT w⟩
  · intro h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact lift_liftT.mpr hu

theorem lower_ofList (β : List (Tuple α)) : lower (ofList β) = ofList (β.map lowerT) := by
  ext w; constructor
  · intro h; exact List.mem_map.mpr ⟨liftT w, h, lowerT_liftT w⟩
  · intro h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact lower_lowerT.mpr hu

/-- [5.15] -/
theorem lower_sum (a b : Value α) : lower (a ⊔ b) = lower a ⊔ lower b := rfl

/-- [5.15] -/
theorem lower_meet (a b : Value α) : lower (a ⊓ b) = lower a ⊓ lower b := rfl

/-- [5.15] -/
theorem lower_tuple (a b : Value α) : lower (a ⋅ b) = lower a ⋅ lower b := by
  rw [← lower_lift (lower a ⋅ lower b), lift_tuple, lift_lower, lift_lower]

/-- `x@n` [5.1] -/
def leaf (x : α) (n : Int) : Value α := single [Atom.leaf x n]

/-- `lift x@n = x@(n+1)` [5.14] -/
theorem lift_leaf (x : α) (n : Int) : lift (leaf x n) = leaf x (n + 1) := by
  unfold leaf; rw [lift_single, liftT_leaf]

/-! ## Typing -/

/-- `e :: T` [6.1] -/
def ofType (e T : Value α) : Prop := lift e ⊑ T

@[inherit_doc] infix:50 " ∷ " => ofType

/-- The values of type `T` are `lower T` [6.2]. -/
theorem ofType_iff_within_lower {e T : Value α} : e ∷ T ↔ e ⊑ lower T := lift_within_iff

/-- `e :: T` exactly when all of `e` fits `T`: `e & lower T = e` [6.3]. -/
theorem ofType_iff_fits {e T : Value α} : e ∷ T ↔ e ⊓ lower T = e := by
  rw [ofType_iff_within_lower, within_iff_meet]

/-- [6.4] -/
theorem ofType_tuple {a b A B : Value α} (ha : a ∷ A) (hb : b ∷ B) : a ⋅ b ∷ A ⋅ B := by
  unfold ofType; rw [lift_tuple]; exact tuple_mono ha hb

/-- [6.5] -/
theorem ofType_sum {a b T : Value α} : a ⊔ b ∷ T ↔ a ∷ T ∧ b ∷ T := sum_within

/-- `() :: ()` [6.6] -/
theorem ofType_unit : (unit : Value α) ∷ unit := by
  unfold ofType; rw [lift_unit]; exact within_refl _

/-- `! :: T` for every `T` [6.7] -/
theorem ofType_nothing (T : Value α) : nothing ∷ T := nothing_within T

/-- `x :: lift A` exactly when `x within A` [6.8] -/
theorem ofType_lift {x A : Value α} : x ∷ lift A ↔ x ⊑ A := lift_within

/-- A type may grow [6.9]. -/
theorem ofType_mono {e T T' : Value α} (h : e ∷ T) (hT : T ⊑ T') : e ∷ T' := within_trans h hT

/-- A value may shrink [6.10]. -/
theorem ofType_anti {e e' T : Value α} (h : e ∷ T) (he : e' ⊑ e) : e' ∷ T :=
  within_trans (lift_mono he) h

/-- `x@n :: x@(n+1)` [6.11] -/
theorem leaf_ofType (x : α) (n : Int) : leaf x n ∷ leaf x (n + 1) := by
  unfold ofType; rw [lift_leaf]; exact within_refl _

/-- `x@n :: x@n` does not hold [6.12]. -/
theorem leaf_not_ofType_self (x : α) (n : Int) : ¬ leaf x n ∷ leaf x n := by
  intro h
  have : leaf x n [Atom.leaf x (n + 1)] := h _ (by rw [lift_leaf]; rfl)
  simp [leaf, single] at this
  omega

/-- The base type `P@n`: every name that passes `P`, at level `n + 1`. `Num` is one of these [6.13]. -/
def baseType (P : α → Prop) (n : Int) : Value α := fun w => ∃ x, P x ∧ w = [Atom.leaf x (n + 1)]

/-- `x@n :: P@n` exactly when `P x` [6.14] -/
theorem leaf_ofType_baseType {P : α → Prop} {x : α} {n : Int} :
    leaf x n ∷ baseType P n ↔ P x := by
  unfold ofType; rw [lift_leaf]
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := h [Atom.leaf x (n + 1)] rfl
    cases e; exact hy
  · intro h w hw; cases hw; exact ⟨x, h, rfl⟩

/-- `lift (t@0 | f@0) = t@1 | f@1` [6.15] -/
theorem bool_is_lift (t f : α) : lift (leaf t 0 ⊔ leaf f 0) = leaf t 1 ⊔ leaf f 1 := by
  rw [lift_sum, lift_leaf, lift_leaf]; rfl

/-- The values `t@0 | f@0` are not their type [6.15]. -/
theorem values_ne_type (t f : α) : leaf t 0 ⊔ leaf f 0 ≠ leaf t 1 ⊔ leaf f 1 := by
  intro h
  have : (leaf t 0 ⊔ leaf f 0) [Atom.leaf t 0] := Or.inl rfl
  rw [h] at this
  rcases this with h | h <;> simp [leaf, single] at h

end Nagelfluh
