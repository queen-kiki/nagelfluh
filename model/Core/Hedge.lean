import Core.Fold

/-!
# Hedge types

A tuple with its nested boxes is a hedge: a row of trees. A hedge type is a value written with
a small, closed list of formers, enough to say every type the language needs and few enough
that a kernel can compute with them:

| written | here | its tuples |
|---|---|---|
| `!`   `()` | `nothing`   `unit` | none; the empty tuple |
| `x@n` | `leaf x n` | one name |
| `P@n` | `baseType P n` | the names that pass `P`, at level `n + 1` |
| | `leafOn n`   `anyLeaf` | any one name at level `n`; any one name |
| `{T}`   `l: T` | `box l T` | a box around a tuple of `T` |
| | `anyBox T` | a box with any label, or none, around a tuple of `T` |
| `S, T`   `S \| T` | `S ⋅ T`   `S ⊔ T` | |
| `T*` | `star T` | every tuple whose atoms are each in `T` |
| `μX. B X` | `lfp B` | the smallest `T` with `B T ⊑ T`; `X` stands only inside a box |
| `A -> B` | `arrow A B` | the functions that ask within `A` and answer within `B` |

Only the arrow holds functions, and each arrow holds those between two smaller types. No hedge
type holds every function.

The rest is written with these:

```text
Atom    = any name | any box of Any                    (anyAtom_eq)
Atom@n  = μA. name at n | any box of A*                (atomOn_eq_lfp)
Any     = Atom*            Univ n = Atom@(n+1)*
```

For each former this file and the ones before it say what `lift`, `unbox`, `&`, `within` and
`fold` do to it. Those laws are the rules a kernel computes types by:

| | laws |
|---|---|
| `lift` | `lift_leaf`, `lift_baseType`, `lift_leafOn`, `lift_anyLeaf`, `lift_box`, `lift_anyBox`, `lift_tuple`, `lift_sum`, `lift_star`, `lift_lfp`, `lift_arrow` |
| `unbox` | `unbox_box`, `unbox_box_ne`, `unbox_anyBox`, `unbox_leaf`, `unbox_baseType`, `unbox_anyLeaf`, `unbox_unit`, `unbox_tuple`, `unbox_sum`, `unbox_star`, `unbox_lfp`, `unbox_lambda` |
| `&` | `meet_sum`, `box_meet_box`, `box_meet_box_ne`, `star_meet_star`, `arrow_meet_arrow`, `lambda_meet_anything` |
| `within` | `sum_within`, `tuple_mono`, `box_within`, `star_mono`, `lfp_induction`, `lfp_unfold`, `arrow_within_arrow` |
| `fold` | `fold_leaf`, `fold_box_within`, `fold_tuple`, `fold_sum`, `fold_lfp_sound` |

`T*` is also `μX. () | T, X` (`star_eq_lfp`), but there `X` stands outside a box. A `μ` whose
variable stands outside a box can say `μX. () | a, X, b`, as many `a` as `b`: no finite machine
recognises that, and `within` between such types cannot be decided. So `T*` is a former of its
own and `μ` goes through a box.

That `within` between hedge types can be decided is `Machine.lean`; between two arrows it is
`within` side by side (`arrow_within_arrow`).

SPEC section 17.
-/

namespace Nagelfluh

universe u
variable {α : Type u}

/-! ## The kinds of single atom -/

/-- Any one name at level `n` [17.1]. -/
def leafOn (n : Int) : Value α := fun w => ∃ x, w = [Atom.leaf x n]

/-- Any one name [17.1]. -/
def anyLeaf : Value α := fun w => ∃ x n, w = [Atom.leaf x n]

/-- A box with any label, or none, around a tuple of `T` [17.2]. -/
def anyBox (T : Value α) : Value α := fun w => ∃ l u, T u ∧ w = [Atom.box l u]

/-- [17.2] -/
theorem anyBox_mono {S T : Value α} (h : S ⊑ T) : anyBox S ⊑ anyBox T := by
  rintro _ ⟨l, u, hu, rfl⟩; exact ⟨l, u, h u hu, rfl⟩

/-- [17.2] -/
theorem box_within_anyBox (l : Option α) (T : Value α) : box l T ⊑ anyBox T := by
  rintro _ ⟨u, hu, rfl⟩; exact ⟨l, u, hu, rfl⟩

/-! ## `Atom`, `Atom@n` and `T*`, written with the formers -/

/-- `Atom`: a name, or a box of any data [17.3]. -/
theorem anyAtom_eq : (anyAtom : Value α) = anyLeaf ⊔ anyBox anything := by
  ext w; constructor
  · rintro ⟨a, rfl, ha⟩
    cases a with
    | leaf x n => exact Or.inl ⟨x, n, rfl⟩
    | box l u => exact Or.inr ⟨l, u, ha, rfl⟩
    | step β b => exact ha.elim
  · rintro (⟨x, n, rfl⟩ | ⟨l, u, hu, rfl⟩)
    · exact ⟨_, rfl, trivial⟩
    · exact ⟨_, rfl, hu⟩

/-- One layer of `Atom@n`: a name at `n`, or a box of a run of `A` [17.4]. -/
def atomLayer (n : Int) (A : Value α) : Value α := leafOn n ⊔ anyBox (star A)

theorem atomLayer_mono (n : Int) {X Y : Value α} (h : X ⊑ Y) : atomLayer n X ⊑ atomLayer n Y :=
  sum_mono (within_refl _) (anyBox_mono (star_mono h))

/-- `Atom@n` is one layer over itself [17.4]. -/
theorem atomOn_unfold (n : Int) : (atomOn n : Value α) = atomLayer n (atomOn n) := by
  ext w; constructor
  · rintro ⟨a, rfl, ha⟩
    cases a with
    | leaf x m =>
      simp only [Atom.onLevel] at ha; subst ha
      exact Or.inl ⟨x, rfl⟩
    | box l u =>
      simp only [Atom.onLevel] at ha
      exact Or.inr ⟨l, u, star_atomOn_iff.mpr ha, rfl⟩
    | step β b => exact ha.elim
  · rintro (⟨x, rfl⟩ | ⟨l, u, hu, rfl⟩)
    · exact ⟨_, rfl, by simp [Atom.onLevel]⟩
    · exact ⟨_, rfl, by simp only [Atom.onLevel]; exact star_atomOn_iff.mp hu⟩

mutual
  theorem lfp_atomLayer_of_onLevel (n : Int) :
      ∀ a : Atom α, a.onLevel n → lfp (atomLayer n) [a]
    | .leaf x m, h => by
      simp only [Atom.onLevel] at h; subst h
      exact lfp_unfold (atomLayer_mono _) _ (Or.inl ⟨x, rfl⟩)
    | .box l u, h => by
      simp only [Atom.onLevel] at h
      exact lfp_unfold (atomLayer_mono n) _
        (Or.inr ⟨l, u, star_lfp_atomLayer_of_onLevel n u h, rfl⟩)
    | .step _ _, h => h.elim
  theorem star_lfp_atomLayer_of_onLevel (n : Int) :
      ∀ w : Tuple α, onLevel n w → star (lfp (atomLayer n)) w
    | [], _ => fun _ ha => nomatch ha
    | a :: w, h => by
      simp only [onLevel] at h
      intro x hx
      rcases List.mem_cons.mp hx with e | hx
      · rw [e]; exact lfp_atomLayer_of_onLevel n a h.1
      · exact star_lfp_atomLayer_of_onLevel n w h.2 x hx
end

/-- `Atom@n = μA. name at n | any box of A*` [17.4] -/
theorem atomOn_eq_lfp (n : Int) : (atomOn n : Value α) = lfp (atomLayer n) := by
  apply within_antisymm
  · rintro _ ⟨a, rfl, ha⟩; exact lfp_atomLayer_of_onLevel n a ha
  · refine lfp_induction ?_
    rw [← atomOn_unfold]; exact within_refl _

/-- `T* = μX. () | T, X`, for a type `T` of single atoms [17.5]. -/
theorem star_eq_lfp {T : Value α} (hT : T ⊑ anyAtom) : star T = lfp (fun X => unit ⊔ T ⋅ X) := by
  have mono : ∀ {X Y : Value α}, X ⊑ Y → unit ⊔ T ⋅ X ⊑ unit ⊔ T ⋅ Y :=
    fun h => sum_mono (within_refl _) (tuple_mono (within_refl _) h)
  apply within_antisymm
  · intro w hw
    induction w with
    | nil => exact lfp_unfold mono _ (Or.inl rfl)
    | cons a w ih =>
      exact lfp_unfold mono _ (Or.inr ⟨[a], w, hw a (by simp),
        ih (fun x hx => hw x (List.mem_cons_of_mem a hx)), rfl⟩)
  · refine lfp_induction ?_
    rintro w (hw | ⟨u, v, hu, hv, rfl⟩)
    · exact unit_within_star T w hw
    · obtain ⟨a, rfl, _⟩ := hT u hu
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · rw [List.mem_singleton.mp h]; exact hu
      · exact hv x h

/-! ## `lift` -/

/-- `lift P@n = P@(n+1)` [17.6] -/
theorem lift_baseType (P : α → Prop) (n : Int) : lift (baseType P n) = baseType P (n + 1) := by
  ext w; constructor
  · rintro ⟨x, hx, e⟩; exact ⟨x, hx, by rw [lowerT_eq_iff.mp e, liftT_leaf]⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [lowerT_eq_iff, liftT_leaf]⟩

/-- [17.6] -/
theorem lift_leafOn (n : Int) : lift (leafOn n : Value α) = leafOn (n + 1) := by
  ext w; constructor
  · rintro ⟨x, e⟩; exact ⟨x, by rw [lowerT_eq_iff.mp e, liftT_leaf]⟩
  · rintro ⟨x, rfl⟩; exact ⟨x, by rw [lowerT_eq_iff, liftT_leaf]⟩

/-- [17.6] -/
theorem lift_anyLeaf : lift (anyLeaf : Value α) = anyLeaf := by
  ext w; constructor
  · rintro ⟨x, n, e⟩; exact ⟨x, n + 1, by rw [lowerT_eq_iff.mp e, liftT_leaf]⟩
  · rintro ⟨x, n, rfl⟩
    exact ⟨x, n - 1, by rw [lowerT_eq_iff, liftT_leaf, Int.sub_add_cancel]⟩

/-- [17.6] -/
theorem lift_anyBox (T : Value α) : lift (anyBox T) = anyBox (lift T) := by
  ext w; constructor
  · rintro ⟨l, u, hu, e⟩
    exact ⟨l, liftT u, lift_liftT.mpr hu, by rw [lowerT_eq_iff.mp e, liftT_box]⟩
  · rintro ⟨l, u, hu, rfl⟩; exact ⟨l, lowerT u, hu, lowerT_box l u⟩

/-! ## `unbox` -/

/-- Opening a box with any label gives its content [17.7]. -/
theorem unbox_anyBox (l : Option α) (T : Value α) : unbox l (anyBox T) = T := by
  ext w; constructor
  · rintro ⟨l', u, hu, e⟩; cases e; exact hu
  · intro h; exact ⟨l, w, h, rfl⟩

/-- A name is not a box [17.8]. -/
theorem unbox_leaf (l : Option α) (x : α) (n : Int) : unbox l (leaf x n) = nothing := by
  ext w; constructor
  · intro h; cases h
  · intro h; exact h.elim

/-- [17.8] -/
theorem unbox_baseType (l : Option α) (P : α → Prop) (n : Int) :
    unbox l (baseType P n) = nothing := by
  ext w; constructor
  · rintro ⟨_, _, e⟩; cases e
  · intro h; exact h.elim

/-- [17.8] -/
theorem unbox_anyLeaf (l : Option α) : unbox l (anyLeaf : Value α) = nothing := by
  ext w; constructor
  · rintro ⟨_, _, e⟩; cases e
  · intro h; exact h.elim

/-- A function is not a box [17.8]. -/
theorem unbox_lambda (l : Option α) (A : Value α) (f : Value α → Value α) :
    unbox l (lambda A f) = nothing := by
  ext w; constructor
  · rintro ⟨_, _, e, _⟩; cases e
  · intro h; exact h.elim

/-- [17.8] -/
theorem unbox_unit (l : Option α) : unbox l (unit : Value α) = nothing := by
  ext w; constructor
  · intro h; cases h
  · intro h; exact h.elim

/-- A tuple `a, b` is one box when one side is that box and the other is `()`:
`unbox (a, b) = (unbox a, b & ()) | (a & (), unbox b)` [17.9]. -/
theorem unbox_tuple (l : Option α) (a b : Value α) :
    unbox l (a ⋅ b) = unbox l a ⋅ (b ⊓ unit) ⊔ (a ⊓ unit) ⋅ unbox l b := by
  ext w; constructor
  · rintro ⟨u, v, hu, hv, e⟩
    cases u with
    | nil =>
      simp at e; subst e
      exact Or.inr ⟨[], w, ⟨hu, rfl⟩, hv, by simp⟩
    | cons x u' =>
      simp at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact Or.inl ⟨w, [], hu, ⟨hv, rfl⟩, by simp⟩
  · rintro (⟨u, v, hu, ⟨hv, rfl⟩, rfl⟩ | ⟨u, v, ⟨hu, rfl⟩, hv, rfl⟩)
    · exact ⟨[Atom.box l u], [], hu, hv, by simp⟩
    · exact ⟨[], [Atom.box l w], hu, hv, by simp⟩

/-- Opening a recursive type is opening its unfolding [17.10]. -/
theorem unbox_lfp (l : Option α) {B : Value α → Value α} (hB : ∀ {X Y}, X ⊑ Y → B X ⊑ B Y) :
    unbox l (lfp B) = unbox l (B (lfp B)) := by
  rw [← lfp_eq hB]

/-! ## `&` -/

/-- Two run types share the runs of what their contents share [17.11]. -/
theorem star_meet_star (S T : Value α) : star S ⊓ star T = star (S ⊓ T) := by
  ext w
  exact ⟨fun h a ha => ⟨h.1 a ha, h.2 a ha⟩,
    fun h => ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩⟩

end Nagelfluh
