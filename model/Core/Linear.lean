import Core.Level

/-!
# Linear formers: boxes, labels, projection

A former is linear when it works on each tuple of its argument on its own: its value on `a` is
the sum of its values on the tuples of `a`. A linear former is given by what it makes of one
tuple (`Linear.on`), and it must do the same one level up (`Linear.lift_on`). Everything else
follows for all of them at once: bigger in, bigger out; sums go through; `lift` goes through;
typing goes through.

| written | here | its tuples |
|---|---|---|
| `{a}` | `box none a` | one box `{u}` for each tuple `u` of `a` |
| `l: a` | `field l a` | one labelled box `l: u` for each tuple `u` of `a` |
| `unbox a` | `unbox none a` | the content of each tuple of `a` that is one box |
| `t.l` | `get l t` | the content of every box labelled `l` in a tuple of `t` |
| `t.i` | `proj i t` | the atom at position `i` of each tuple of `t` |

A label is part of its box: `l: a` is not a box around a name `l`, and a label has no level.

SPEC sections 7 to 9.
-/

namespace Nagelfluh

universe u
variable {α : Type u}

/-! ## What all linear formers share -/

/-- A linear former [7.1]. -/
structure Linear (α : Type u) where
  /-- What it makes of one tuple. -/
  on : Tuple α → Value α
  /-- One level up it does the same. -/
  lift_on : ∀ u, lift (on u) = on (liftT u)

/-- A linear former on a value: on each of its tuples, summed [7.1]. -/
def Linear.run (L : Linear α) (a : Value α) : Value α := fun w => ∃ u, a u ∧ L.on u w

theorem Linear.run_single (L : Linear α) (u : Tuple α) : L.run (single u) = L.on u := by
  ext w; constructor
  · rintro ⟨v, hv, hw⟩; cases hv; exact hw
  · intro h; exact ⟨u, rfl, h⟩

/-- Bigger in, bigger out [7.2]. -/
theorem Linear.run_mono (L : Linear α) {a b : Value α} (h : a ⊑ b) : L.run a ⊑ L.run b := by
  rintro w ⟨u, hu, hw⟩; exact ⟨u, h u hu, hw⟩

/-- Sums go through [7.3]. -/
theorem Linear.run_sum (L : Linear α) (a b : Value α) : L.run (a ⊔ b) = L.run a ⊔ L.run b := by
  ext w; constructor
  · rintro ⟨u, hu | hu, hw⟩
    · exact Or.inl ⟨u, hu, hw⟩
    · exact Or.inr ⟨u, hu, hw⟩
  · rintro (⟨u, hu, hw⟩ | ⟨u, hu, hw⟩)
    · exact ⟨u, Or.inl hu, hw⟩
    · exact ⟨u, Or.inr hu, hw⟩

/-- [7.3] -/
theorem Linear.run_nothing (L : Linear α) : L.run nothing = nothing := by
  ext w; constructor
  · rintro ⟨_, h, _⟩; exact h
  · intro h; exact h.elim

/-- `lift` goes through [7.4]. -/
theorem Linear.lift_run (L : Linear α) (a : Value α) : lift (L.run a) = L.run (lift a) := by
  ext w; constructor
  · rintro ⟨u, hu, hw⟩
    refine ⟨liftT u, lift_liftT.mpr hu, ?_⟩
    rw [← L.lift_on u]; exact hw
  · rintro ⟨u, hu, hw⟩
    refine ⟨lowerT u, hu, ?_⟩
    have h := L.lift_on (lowerT u)
    rw [liftT_lowerT] at h
    show lift (L.on (lowerT u)) w
    rw [h]; exact hw

/-- Typing goes through: `t :: T` gives `L t :: L T` [7.5]. -/
theorem Linear.ofType_run (L : Linear α) {t T : Value α} (h : t ∷ T) : L.run t ∷ L.run T := by
  unfold ofType; rw [L.lift_run]; exact L.run_mono h

/-! ## Boxes and labels -/

/-- `{a}`, or `l: a` with a label: each tuple of `a` in a box of its own [8.1]. -/
def box (label : Option α) (a : Value α) : Value α :=
  fun w => ∃ u, a u ∧ w = [Atom.box label u]

/-- `l: a` [8.1] -/
abbrev field (l : α) (a : Value α) : Value α := box (some l) a

/-- The content of each tuple of `a` that is one box with this label [8.2]. -/
def unbox (label : Option α) (a : Value α) : Value α := fun w => a [Atom.box label w]

/-- `box` as a linear former [7.6]. -/
def Linear.boxing (label : Option α) : Linear α where
  on u := single [Atom.box label u]
  lift_on u := by rw [lift_single, liftT_box]

/-- `unbox` as a linear former [7.6]. -/
def Linear.unboxing (label : Option α) : Linear α where
  on u := fun w => u = [Atom.box label w]
  lift_on u := by
    ext w
    show u = [Atom.box label (lowerT w)] ↔ liftT u = [Atom.box label w]
    rw [liftT_eq_iff, lowerT_box]

theorem Linear.run_boxing (label : Option α) (a : Value α) :
    (Linear.boxing label).run a = box label a :=
  rfl

theorem Linear.run_unboxing (label : Option α) (a : Value α) :
    (Linear.unboxing label).run a = unbox label a := by
  ext w; constructor
  · rintro ⟨u, hu, rfl⟩; exact hu
  · intro h; exact ⟨_, h, rfl⟩

/-- `{a | b} = {a} | {b}`, and `l: (a | b) = (l: a) | (l: b)` [8.3] -/
theorem box_sum (l : Option α) (a b : Value α) : box l (a ⊔ b) = box l a ⊔ box l b :=
  (Linear.boxing l).run_sum a b

/-- `{!} = !` [8.4] -/
theorem box_nothing (l : Option α) : box l (nothing : Value α) = nothing :=
  (Linear.boxing l).run_nothing

/-- [8.5] -/
theorem box_mono (l : Option α) {a b : Value α} (h : a ⊑ b) : box l a ⊑ box l b :=
  (Linear.boxing l).run_mono h

/-- `{a} within {b}` exactly when `a within b` [8.5] -/
theorem box_within {l : Option α} {a b : Value α} : box l a ⊑ box l b ↔ a ⊑ b := by
  constructor
  · intro h u hu
    obtain ⟨v, hv, e⟩ := h [Atom.box l u] ⟨u, hu, rfl⟩
    cases e; exact hv
  · exact box_mono l

/-- `lift {a} = {lift a}` [8.6] -/
theorem lift_box (l : Option α) (a : Value α) : lift (box l a) = box l (lift a) :=
  (Linear.boxing l).lift_run a

/-- `{a} :: {A}` exactly when `a :: A`; with a label, `(l: e) :: (l: T)` [8.7] -/
theorem ofType_box {l : Option α} {a A : Value α} : box l a ∷ box l A ↔ a ∷ A := by
  unfold ofType; rw [lift_box]; exact box_within

/-- Two boxes with one label share the box of what their contents share [8.8]. -/
theorem box_meet_box (l : Option α) (a b : Value α) : box l a ⊓ box l b = box l (a ⊓ b) := by
  ext w; constructor
  · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, e⟩⟩
    simp at e; subst e
    exact ⟨u, ⟨hu, hv⟩, rfl⟩
  · rintro ⟨u, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨u, ha, rfl⟩, ⟨u, hb, rfl⟩⟩

/-- Boxes with different labels share nothing [8.9]. -/
theorem box_meet_box_ne {l l' : Option α} (h : l ≠ l') (a b : Value α) :
    box l a ⊓ box l' b = nothing := by
  ext w; constructor
  · rintro ⟨⟨u, _, rfl⟩, ⟨v, _, e⟩⟩
    simp at e; exact h e.1
  · intro h; exact h.elim

/-- Opening a box gives what went in [8.10]. -/
theorem unbox_box (l : Option α) (a : Value α) : unbox l (box l a) = a := by
  ext w; constructor
  · rintro ⟨u, hu, e⟩; cases e; exact hu
  · intro h; exact ⟨w, h, rfl⟩

/-- A box with another label has nothing under this one [8.10]. -/
theorem unbox_box_ne {l l' : Option α} (h : l ≠ l') (a : Value α) :
    unbox l (box l' a) = nothing := by
  ext w; constructor
  · rintro ⟨u, _, e⟩; cases e; exact h rfl
  · intro h; exact h.elim

/-- Boxing what was opened gives back at most what was there [8.11]. -/
theorem box_unbox_within (l : Option α) (a : Value α) : box l (unbox l a) ⊑ a := by
  rintro _ ⟨u, hu, rfl⟩; exact hu

/-- [8.12] -/
theorem unbox_mono (l : Option α) {a b : Value α} (h : a ⊑ b) : unbox l a ⊑ unbox l b :=
  fun _ hw => h _ hw

/-- [8.12] -/
theorem unbox_sum (l : Option α) (a b : Value α) : unbox l (a ⊔ b) = unbox l a ⊔ unbox l b := rfl

/-- [8.13] -/
theorem lift_unbox (l : Option α) (a : Value α) : lift (unbox l a) = unbox l (lift a) := by
  rw [← Linear.run_unboxing, ← Linear.run_unboxing]; exact (Linear.unboxing l).lift_run a

/-- [8.14] -/
theorem ofType_unbox (l : Option α) {t T : Value α} (h : t ∷ T) : unbox l t ∷ unbox l T := by
  rw [← Linear.run_unboxing, ← Linear.run_unboxing]; exact (Linear.unboxing l).ofType_run h

/-! ## Label lookup -/

/-- `t.l`: the content of every box labelled `l` in a tuple of `t` [9.1]. -/
def get (l : α) (t : Value α) : Value α := fun w => ∃ u, t u ∧ Atom.box (some l) w ∈ u

/-- `get` as a linear former [7.6]. -/
def Linear.getting (l : α) : Linear α where
  on u := fun w => Atom.box (some l) w ∈ u
  lift_on u := by
    ext w
    show Atom.box (some l) (lowerT w) ∈ u ↔ Atom.box (some l) w ∈ liftT u
    rw [mem_liftT]; simp [Atom.shift, lowerT]

theorem Linear.run_getting (l : α) (t : Value α) : (Linear.getting l).run t = get l t := rfl

/-- `(a | b).l = a.l | b.l` [9.2] -/
theorem get_sum (l : α) (a b : Value α) : get l (a ⊔ b) = get l a ⊔ get l b :=
  (Linear.getting l).run_sum a b

/-- `a within b` gives `a.l within b.l` [9.7] -/
theorem get_mono (l : α) {a b : Value α} (h : a ⊑ b) : get l a ⊑ get l b :=
  (Linear.getting l).run_mono h

/-- `lift (t.l) = (lift t).l` [9.6] -/
theorem lift_get (l : α) (t : Value α) : lift (get l t) = get l (lift t) :=
  (Linear.getting l).lift_run t

/-- `t :: T` gives `t.l :: T.l` [9.8] -/
theorem ofType_get (l : α) {t T : Value α} (h : t ∷ T) : get l t ∷ get l T :=
  (Linear.getting l).ofType_run h

/-- `(l: e).l = e` [9.3] -/
theorem get_field (l : α) (e : Value α) : get l (field l e) = e := by
  ext w; constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hm⟩
    simp at hm; rw [hm]; exact hu
  · intro h; exact ⟨[Atom.box (some l) w], ⟨w, h, rfl⟩, by simp⟩

/-- `(l: a, l: b).l = a | b`, when neither is `!` [9.4] -/
theorem get_twice (l : α) (a b : Value α) (ha : Inhabited a) (hb : Inhabited b) :
    get l (field l a ⋅ field l b) = a ⊔ b := by
  obtain ⟨wa, hwa⟩ := ha
  obtain ⟨wb, hwb⟩ := hb
  ext w; constructor
  · rintro ⟨_, ⟨_, _, ⟨ua, hua, rfl⟩, ⟨ub, hub, rfl⟩, rfl⟩, hm⟩
    simp at hm
    rcases hm with e | e
    · rw [e]; exact Or.inl hua
    · rw [e]; exact Or.inr hub
  · rintro (h | h)
    · exact ⟨_, ⟨_, _, ⟨w, h, rfl⟩, ⟨wb, hwb, rfl⟩, rfl⟩, by simp⟩
    · exact ⟨_, ⟨_, _, ⟨wa, hwa, rfl⟩, ⟨w, h, rfl⟩, rfl⟩, by simp⟩

/-- A label that no tuple has gives `!` [9.5]. -/
theorem get_missing (l : α) (t : Value α) (h : ∀ u, t u → ∀ c, Atom.box (some l) c ∉ u) :
    get l t = nothing := by
  ext w; constructor
  · rintro ⟨u, hu, hm⟩; exact h u hu w hm
  · intro h; exact h.elim

/-- Every atom of every tuple of `t`, each as a tuple of its own [9.9]. -/
def atoms (t : Value α) : Value α := fun w => ∃ u x, t u ∧ x ∈ u ∧ w = [x]

/-- Looking up a label is opening the boxes among the atoms [9.9]. -/
theorem get_eq_unbox_atoms (l : α) (t : Value α) : get l t = unbox (some l) (atoms t) := by
  ext w; constructor
  · rintro ⟨u, hu, hm⟩; exact ⟨u, _, hu, hm, rfl⟩
  · rintro ⟨u, x, hu, hm, e⟩; cases e; exact ⟨u, hu, hm⟩

/-! ## Projection -/

/-- `t.i`: the atom at position `i`, counted from 0, of each tuple of `t` that has one [9.10]. -/
def proj (i : Nat) (t : Value α) : Value α := fun w => ∃ u, t u ∧ ∃ x, u[i]? = some x ∧ w = [x]

/-- `proj` as a linear former [7.6]. -/
def Linear.projecting (i : Nat) : Linear α where
  on u := fun w => ∃ x, u[i]? = some x ∧ w = [x]
  lift_on u := by
    ext w; constructor
    · rintro ⟨x, hx, hw⟩
      refine ⟨x.shift 1, by rw [getElem?_liftT, hx]; rfl, ?_⟩
      rw [lowerT_eq_iff.mp hw, liftT_cons]; rfl
    · rintro ⟨y, hy, rfl⟩
      rw [getElem?_liftT, Option.map_eq_some_iff] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine ⟨x, hx, ?_⟩
      rw [lowerT_eq_iff, liftT_cons]; rfl

theorem Linear.run_projecting (i : Nat) (t : Value α) : (Linear.projecting i).run t = proj i t :=
  rfl

/-- `(a | b).i = a.i | b.i` [9.11] -/
theorem proj_sum (i : Nat) (a b : Value α) : proj i (a ⊔ b) = proj i a ⊔ proj i b :=
  (Linear.projecting i).run_sum a b

/-- `!.i = !` [9.12] -/
theorem proj_nothing (i : Nat) : proj i (nothing : Value α) = nothing :=
  (Linear.projecting i).run_nothing

/-- `().i = !`: past the end there is nothing [9.12]. -/
theorem proj_unit (i : Nat) : proj i (unit : Value α) = nothing := by
  ext w; constructor
  · rintro ⟨u, hu, x, hx, _⟩; cases hu; simp at hx
  · intro h; exact h.elim

/-- `(x@n, b).0 = x@n`, unless `b` is `!` [9.13] -/
theorem proj_head (x : α) (n : Int) (b : Value α) (hb : Inhabited b) :
    proj 0 (leaf x n ⋅ b) = leaf x n := by
  obtain ⟨v, hv⟩ := hb
  ext w; constructor
  · rintro ⟨_, ⟨u, v', hu, _, rfl⟩, y, hy, rfl⟩
    cases hu; simp at hy; subst hy; rfl
  · intro h; cases h
    exact ⟨Atom.leaf x n :: v, ⟨[Atom.leaf x n], v, rfl, hv, rfl⟩, Atom.leaf x n, by simp, rfl⟩

/-- `(x@n, b).(i+1) = b.i` [9.14] -/
theorem proj_tail (x : α) (n : Int) (i : Nat) (b : Value α) :
    proj (i + 1) (leaf x n ⋅ b) = proj i b := by
  ext w; constructor
  · rintro ⟨_, ⟨u, v, hu, hv, rfl⟩, y, hy, rfl⟩
    cases hu; simp at hy; exact ⟨v, hv, y, hy, rfl⟩
  · rintro ⟨v, hv, y, hy, rfl⟩
    exact ⟨Atom.leaf x n :: v, ⟨[Atom.leaf x n], v, rfl, hv, rfl⟩, y, by simpa using hy, rfl⟩

/-- `lift (t.i) = (lift t).i` [9.15] -/
theorem lift_proj (i : Nat) (t : Value α) : lift (proj i t) = proj i (lift t) :=
  (Linear.projecting i).lift_run t

/-- `a within b` gives `a.i within b.i` [9.16] -/
theorem proj_mono (i : Nat) {a b : Value α} (h : a ⊑ b) : proj i a ⊑ proj i b :=
  (Linear.projecting i).run_mono h

/-- `t :: T` gives `t.i :: T.i` [9.17] -/
theorem ofType_proj (i : Nat) {t T : Value α} (h : t ∷ T) : proj i t ∷ proj i T :=
  (Linear.projecting i).ofType_run h

/-! ## `lift` and `lower` are linear too -/

/-- `lift` as a linear former [7.6]. -/
def Linear.lifting : Linear α where
  on u := single (liftT u)
  lift_on u := lift_single (liftT u)

/-- `lower` as a linear former [7.6]. -/
def Linear.lowering : Linear α where
  on u := single (lowerT u)
  lift_on u := by rw [lift_single, liftT_lowerT, lowerT_liftT]

theorem Linear.run_lifting (a : Value α) : Linear.lifting.run a = lift a := by
  ext w; exact lift_iff.symm

theorem Linear.run_lowering (a : Value α) : Linear.lowering.run a = lower a := by
  ext w; constructor
  · rintro ⟨u, hu, rfl⟩; simpa [lower] using hu
  · intro h; exact ⟨liftT w, h, (lowerT_liftT w).symm⟩

end Nagelfluh
