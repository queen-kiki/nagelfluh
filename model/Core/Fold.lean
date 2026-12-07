import Core.Function
import Core.Universe

/-!
# `fold` and recursive types

`fold F a` rebuilds `a` from the inside out and hands every box, once its content is folded, to
`F`. Names and steps stay as they are. With `h = fold F`:

```text
h (x@n)   = x@n
h (u, v)  = h u, h v
h {u}     = F {h u}          and with a label,  h (l: u) = F (l: h u)
```

So `F` sees one layer at a time, label included, and can choose by label. Folding with the
identity gives the value back (`fold_identity`; for data, with the identity on `Any`,
`fold_identity_data`).

A recursive type is a least fixed point: `lfp B` is the smallest `T` with `B T ⊑ T`, written
`μX. B X`. To show that `fold F` of a recursive type stays within `T`, show it for one layer
(`fold_lfp_sound`).

SPEC sections 15 and 16.
-/

namespace Nagelfluh

universe u
variable {α : Type u}

/-! ## Folding -/

mutual
  /-- One atom, folded: a box is folded inside and then given to `F` [15.1]. -/
  def foldAtom (F : Value α) : Atom α → Value α
    | .leaf x n => single [Atom.leaf x n]
    | .step β b => single [Atom.step β b]
    | .box l w => app F (box l (foldTuple F w))
  /-- One tuple, folded: its atoms folded, side by side [15.1]. -/
  def foldTuple (F : Value α) : Tuple α → Value α
    | [] => unit
    | a :: w => foldAtom F a ⋅ foldTuple F w
end

/-- `fold F a`: every tuple of `a`, folded [15.1]. -/
def fold (F a : Value α) : Value α := fun r => ∃ w, a w ∧ foldTuple F w r

theorem foldTuple_append (F : Value α) :
    ∀ u v : Tuple α, foldTuple F (u ++ v) = foldTuple F u ⋅ foldTuple F v
  | [], v => by simp [foldTuple, unit_tuple]
  | a :: u, v => by simp [foldTuple, foldTuple_append F u v, tuple_assoc]

theorem foldTuple_one (F : Value α) (a : Atom α) : foldTuple F [a] = foldAtom F a := by
  simp [foldTuple, tuple_unit]

theorem fold_single (F : Value α) (w : Tuple α) : fold F (single w) = foldTuple F w := by
  ext r; constructor
  · rintro ⟨v, hv, hr⟩; cases hv; exact hr
  · intro h; exact ⟨w, rfl, h⟩

/-- [15.2] -/
theorem fold_nothing (F : Value α) : fold F nothing = nothing := by
  ext r; constructor
  · rintro ⟨_, h, _⟩; exact h
  · intro h; exact h.elim

/-- [15.2] -/
theorem fold_unit (F : Value α) : fold F unit = unit := fold_single F []

/-- [15.3] -/
theorem fold_sum (F a b : Value α) : fold F (a ⊔ b) = fold F a ⊔ fold F b := by
  ext r; constructor
  · rintro ⟨w, hw | hw, hr⟩
    · exact Or.inl ⟨w, hw, hr⟩
    · exact Or.inr ⟨w, hw, hr⟩
  · rintro (⟨w, hw, hr⟩ | ⟨w, hw, hr⟩)
    · exact ⟨w, Or.inl hw, hr⟩
    · exact ⟨w, Or.inr hw, hr⟩

/-- [15.4] -/
theorem fold_tuple (F a b : Value α) : fold F (a ⋅ b) = fold F a ⋅ fold F b := by
  ext r; constructor
  · rintro ⟨_, ⟨u, v, hu, hv, rfl⟩, hr⟩
    rw [foldTuple_append] at hr
    obtain ⟨r₁, r₂, hr₁, hr₂, rfl⟩ := hr
    exact ⟨r₁, r₂, ⟨u, hu, hr₁⟩, ⟨v, hv, hr₂⟩, rfl⟩
  · rintro ⟨r₁, r₂, ⟨u, hu, hr₁⟩, ⟨v, hv, hr₂⟩, rfl⟩
    refine ⟨u ++ v, ⟨u, v, hu, hv, rfl⟩, ?_⟩
    rw [foldTuple_append]; exact ⟨r₁, r₂, hr₁, hr₂, rfl⟩

/-- A name stays as it is [15.5]. -/
theorem fold_leaf (F : Value α) (x : α) (n : Int) : fold F (leaf x n) = leaf x n := by
  unfold leaf; rw [fold_single, foldTuple_one]; rfl

/-- A box around one tuple: fold the content, box it again, give it to `F` [15.6]. -/
theorem fold_box_single (F : Value α) (l : Option α) (w : Tuple α) :
    fold F (box l (single w)) = app F (box l (foldTuple F w)) := by
  have h : box l (single w) = single [Atom.box l w] := by
    ext v; constructor
    · rintro ⟨u, hu, rfl⟩; cases hu; rfl
    · intro hv; exact ⟨w, rfl, hv⟩
  rw [h, fold_single, foldTuple_one]; rfl

/-- A box around any value: `F` gets at most the box of the folded content [15.7]. -/
theorem fold_box_within (F : Value α) (l : Option α) (a : Value α) :
    fold F (box l a) ⊑ app F (box l (fold F a)) := by
  rintro r ⟨_, ⟨w, hw, rfl⟩, hr⟩
  rw [foldTuple_one] at hr
  exact app_mono (within_refl F) (box_mono l fun v hv => ⟨w, hw, hv⟩) r hr

/-! ## A fold of something is something -/

mutual
  /-- `F` is given `x` while the atom is folded. -/
  def givenAtom (F : Value α) : Atom α → Value α → Prop
    | .leaf _ _, _ => False
    | .step _ _, _ => False
    | .box l w, x => x = box l (foldTuple F w) ∨ givenTuple F w x
  /-- `F` is given `x` while the tuple is folded. -/
  def givenTuple (F : Value α) : Tuple α → Value α → Prop
    | [], _ => False
    | a :: w, x => givenAtom F a x ∨ givenTuple F w x
end

/-- `foldGiven F a x`: `x` is one of the pieces `F` is given while `a` is folded: a box of a
tuple of `a`, its content folded [15.13]. -/
def foldGiven (F a x : Value α) : Prop := ∃ w, a w ∧ givenTuple F w x

mutual
  theorem foldAtom_inhabited {F : Value α} : ∀ a : Atom α,
      (∀ x, givenAtom F a x → Inhabited x → Inhabited (app F x)) → Inhabited (foldAtom F a)
    | .leaf x n, _ => ⟨_, rfl⟩
    | .step β b, _ => ⟨_, rfl⟩
    | .box l w, h => by
      obtain ⟨u, hu⟩ := foldTuple_inhabited w fun x hx => h x (Or.inr hx)
      exact h _ (Or.inl rfl) ⟨[Atom.box l u], u, hu, rfl⟩
  theorem foldTuple_inhabited {F : Value α} : ∀ w : Tuple α,
      (∀ x, givenTuple F w x → Inhabited x → Inhabited (app F x)) → Inhabited (foldTuple F w)
    | [], _ => ⟨[], rfl⟩
    | a :: w, h => by
      obtain ⟨u, hu⟩ := foldAtom_inhabited a fun x hx => h x (Or.inl hx)
      obtain ⟨v, hv⟩ := foldTuple_inhabited w fun x hx => h x (Or.inr hx)
      exact ⟨u ++ v, u, v, hu, hv, rfl⟩
end

/-- A fold of something is something, when `F` gives something for every piece it is given
that is something [15.13]. -/
theorem fold_inhabited {F a : Value α} (ha : Inhabited a)
    (h : ∀ x, foldGiven F a x → Inhabited x → Inhabited (app F x)) : Inhabited (fold F a) := by
  obtain ⟨w, hw⟩ := ha
  obtain ⟨r, hr⟩ := foldTuple_inhabited w fun x hx => h x ⟨w, hw, hx⟩
  exact ⟨r, w, hw, hr⟩

/-! ## Bigger in, bigger out; continuity; `lift` -/

mutual
  theorem foldAtom_mono {F F' : Value α} (hF : F ⊑ F') : ∀ a : Atom α, foldAtom F a ⊑ foldAtom F' a
    | .leaf _ _ => within_refl _
    | .step _ _ => within_refl _
    | .box l w => app_mono hF (box_mono l (foldTuple_mono hF w))
  theorem foldTuple_mono {F F' : Value α} (hF : F ⊑ F') :
      ∀ w : Tuple α, foldTuple F w ⊑ foldTuple F' w
    | [] => within_refl _
    | a :: w => tuple_mono (foldAtom_mono hF a) (foldTuple_mono hF w)
end

/-- [15.8] -/
theorem fold_mono {F F' a a' : Value α} (hF : F ⊑ F') (ha : a ⊑ a') : fold F a ⊑ fold F' a' := by
  rintro r ⟨w, hw, hr⟩; exact ⟨w, ha w hw, foldTuple_mono hF w r hr⟩

mutual
  theorem givenAtom_mono {F F' : Value α} (hF : F ⊑ F') : ∀ (a : Atom α) (x : Value α),
      givenAtom F a x → ∃ x', givenAtom F' a x' ∧ x ⊑ x'
    | .leaf _ _, _, h => h.elim
    | .step _ _, _, h => h.elim
    | .box l w, x, h => by
      rcases h with rfl | h
      · exact ⟨_, Or.inl rfl, box_mono l (foldTuple_mono hF w)⟩
      · obtain ⟨x', hx', hle⟩ := givenTuple_mono hF w x h
        exact ⟨x', Or.inr hx', hle⟩
  theorem givenTuple_mono {F F' : Value α} (hF : F ⊑ F') : ∀ (w : Tuple α) (x : Value α),
      givenTuple F w x → ∃ x', givenTuple F' w x' ∧ x ⊑ x'
    | [], _, h => h.elim
    | a :: w, x, h => by
      rcases h with h | h
      · obtain ⟨x', hx', hle⟩ := givenAtom_mono hF a x h
        exact ⟨x', Or.inl hx', hle⟩
      · obtain ⟨x', hx', hle⟩ := givenTuple_mono hF w x h
        exact ⟨x', Or.inr hx', hle⟩
end

/-- Folding more with a bigger function gives it, for every piece, a piece that holds it
[15.14]. -/
theorem foldGiven_mono {F F' a a' x : Value α} (hF : F ⊑ F') (ha : a ⊑ a')
    (h : foldGiven F a x) : ∃ x', foldGiven F' a' x' ∧ x ⊑ x' := by
  obtain ⟨w, hw, hx⟩ := h
  obtain ⟨x', hx', hle⟩ := givenTuple_mono hF w x hx
  exact ⟨x', ⟨w, ha w hw, hx'⟩, hle⟩

mutual
  theorem Cont_foldAtom {f : Value α → Value α} (hf : Cont f) :
      ∀ a : Atom α, Cont (fun X => foldAtom (f X) a)
    | .leaf _ _ => Cont_const _
    | .step _ _ => Cont_const _
    | .box l w => Cont_app hf ((Linear.boxing l).cont (Cont_foldTuple hf w))
  theorem Cont_foldTuple {f : Value α → Value α} (hf : Cont f) :
      ∀ w : Tuple α, Cont (fun X => foldTuple (f X) w)
    | [] => Cont_const _
    | a :: w => Cont_tuple (Cont_foldAtom hf a) (Cont_foldTuple hf w)
end

/-- [15.12] -/
theorem Cont_fold {f g : Value α → Value α} (hf : Cont f) (hg : Cont g) :
    Cont (fun X => fold (f X) (g X)) := by
  intro X r; constructor
  · rintro ⟨w, hw, hr⟩
    obtain ⟨β₁, h₁, hgw⟩ := (hg X w).mp hw
    obtain ⟨β₂, h₂, hfr⟩ := (Cont_foldTuple hf w X r).mp hr
    exact ⟨β₁ ++ β₂, ofList_append_within h₁ h₂, w, hg.mono (ofList_append_left β₁ β₂) w hgw,
      (Cont_foldTuple hf w).mono (ofList_append_right β₁ β₂) r hfr⟩
  · rintro ⟨β, hβ, w, hgw, hfr⟩
    exact ⟨w, hg.mono hβ w hgw, (Cont_foldTuple hf w).mono hβ r hfr⟩

mutual
  theorem lift_foldAtom (F : Value α) :
      ∀ a : Atom α, lift (foldAtom F a) = foldAtom (lift F) (a.shift 1)
    | .leaf x n => by
      simp only [Atom.shift, foldAtom]; rw [lift_single, liftT_leaf]
    | .step β b => by
      simp only [Atom.shift, foldAtom]; rw [lift_single, liftT_step, shiftTs_eq_map]; rfl
    | .box l w => by
      simp only [Atom.shift, foldAtom]; rw [lift_app, lift_box, lift_foldTuple F w]; rfl
  theorem lift_foldTuple (F : Value α) :
      ∀ w : Tuple α, lift (foldTuple F w) = foldTuple (lift F) (liftT w)
    | [] => by simp [foldTuple, lift_unit]
    | a :: w => by
      rw [liftT_cons]; simp only [foldTuple]
      rw [lift_tuple, lift_foldAtom F a, lift_foldTuple F w]
end

/-- `lift (fold F a) = fold (lift F) (lift a)` [15.9] -/
theorem lift_fold (F a : Value α) : lift (fold F a) = fold (lift F) (lift a) := by
  ext r; constructor
  · rintro ⟨w, hw, hr⟩
    refine ⟨liftT w, lift_liftT.mpr hw, ?_⟩
    rw [← lift_foldTuple]; exact hr
  · rintro ⟨w, hw, hr⟩
    refine ⟨lowerT w, hw, ?_⟩
    have h := lift_foldTuple F (lowerT w)
    rw [liftT_lowerT] at h
    rw [← h] at hr; exact hr

/-! ## Folding with the identity -/

mutual
  theorem foldAtom_identity :
      ∀ a : Atom α, foldAtom (lambda everything fun x => x) a = single [a]
    | .leaf _ _ => rfl
    | .step _ _ => rfl
    | .box l w => by
      simp only [foldAtom]; rw [foldTuple_identity w, app_identity]
      ext v; constructor
      · rintro ⟨⟨u, hu, rfl⟩, _⟩; cases hu; rfl
      · intro hv; exact ⟨⟨w, rfl, hv⟩, trivial⟩
  theorem foldTuple_identity :
      ∀ w : Tuple α, foldTuple (lambda everything fun x => x) w = single w
    | [] => rfl
    | a :: w => by
      simp only [foldTuple]; rw [foldAtom_identity a, foldTuple_identity w, single_tuple]; rfl
end

/-- Folding with the identity on every tuple changes nothing [15.10]. -/
theorem fold_identity (a : Value α) : fold (lambda everything fun x => x) a = a := by
  ext r; constructor
  · rintro ⟨w, hw, hr⟩; rw [foldTuple_identity] at hr; cases hr; exact hw
  · intro h; exact ⟨r, h, by rw [foldTuple_identity]; rfl⟩

mutual
  theorem foldAtom_identity_data :
      ∀ a : Atom α, a.isData → foldAtom (lambda anything fun x => x) a = single [a]
    | .leaf _ _, _ => rfl
    | .step _ _, h => h.elim
    | .box l w, h => by
      simp only [foldAtom]; rw [foldTuple_identity_data w h, app_identity]
      ext v; constructor
      · rintro ⟨⟨u, hu, rfl⟩, _⟩; cases hu; rfl
      · intro hv; cases hv
        exact ⟨⟨w, rfl, rfl⟩, show isData [Atom.box l w] from ⟨h, trivial⟩⟩
  theorem foldTuple_identity_data :
      ∀ w : Tuple α, isData w → foldTuple (lambda anything fun x => x) w = single w
    | [], _ => rfl
    | a :: w, h => by
      simp only [foldTuple]
      rw [foldAtom_identity_data a h.1, foldTuple_identity_data w h.2, single_tuple]; rfl
end

/-- Folding data with the identity on `Any` changes nothing [15.10]. -/
theorem fold_identity_data {a : Value α} (ha : a ⊑ anything) :
    fold (lambda anything fun x => x) a = a := by
  ext r; constructor
  · rintro ⟨w, hw, hr⟩
    rw [foldTuple_identity_data w (ha w hw)] at hr
    cases hr; exact hw
  · intro h; exact ⟨r, h, by rw [foldTuple_identity_data r (ha r h)]; rfl⟩

/-! ## A value closed under folding -/

/-- `T` is closed under what `fold F` does: it holds `()`, tuples of its tuples, and `F` of a
box of its tuples [15.11]. -/
structure FoldClosed (F T : Value α) : Prop where
  unit_mem : unit ⊑ T
  tuple_closed : T ⋅ T ⊑ T
  box_closed : ∀ l, app F (box l T) ⊑ T

mutual
  theorem foldAtom_within_closed {F T : Value α} (hT : FoldClosed F T)
      (hLeaves : ∀ a : Atom α, (∀ l w, a ≠ Atom.box l w) → T [a]) :
      ∀ a : Atom α, foldAtom F a ⊑ T
    | .leaf x n => by
      intro w hw; cases hw; exact hLeaves _ (fun _ _ h => by cases h)
    | .step β b => by
      intro w hw; cases hw; exact hLeaves _ (fun _ _ h => by cases h)
    | .box l w =>
      within_trans (app_mono (within_refl F) (box_mono l (foldTuple_within_closed hT hLeaves w)))
        (hT.box_closed l)
  theorem foldTuple_within_closed {F T : Value α} (hT : FoldClosed F T)
      (hLeaves : ∀ a : Atom α, (∀ l w, a ≠ Atom.box l w) → T [a]) :
      ∀ w : Tuple α, foldTuple F w ⊑ T
    | [] => hT.unit_mem
    | a :: w =>
      within_trans
        (tuple_mono (foldAtom_within_closed hT hLeaves a) (foldTuple_within_closed hT hLeaves w))
        hT.tuple_closed
end

/-- Folding anything lands in a value that is closed under folding and holds every name and
step. This is how `fold` of `Any` or of a universe gets a type [15.11]. -/
theorem fold_within_closed {F T : Value α} (hT : FoldClosed F T)
    (hLeaves : ∀ a : Atom α, (∀ l w, a ≠ Atom.box l w) → T [a]) (a : Value α) : fold F a ⊑ T := by
  rintro r ⟨w, _, hr⟩; exact foldTuple_within_closed hT hLeaves w r hr

/-! ## Recursive types -/

/-- `μX. B X`: the smallest `T` with `B T ⊑ T` [16.1]. -/
def lfp (B : Value α → Value α) : Value α := fun w => ∀ T : Value α, B T ⊑ T → T w

/-- Induction: whatever `B` keeps within itself holds all of `μX. B X` [16.2]. -/
theorem lfp_induction {B : Value α → Value α} {T : Value α} (h : B T ⊑ T) : lfp B ⊑ T :=
  fun _ hw => hw T h

/-- [16.3] -/
theorem lfp_unfold {B : Value α → Value α} (hB : ∀ {X Y}, X ⊑ Y → B X ⊑ B Y) :
    B (lfp B) ⊑ lfp B :=
  fun w hw _ hT => hT w (hB (lfp_induction hT) w hw)

/-- [16.3] -/
theorem lfp_fold {B : Value α → Value α} (hB : ∀ {X Y}, X ⊑ Y → B X ⊑ B Y) :
    lfp B ⊑ B (lfp B) :=
  lfp_induction (hB (lfp_unfold hB))

/-- A recursive type is its own unfolding [16.3]. -/
theorem lfp_eq {B : Value α → Value α} (hB : ∀ {X Y}, X ⊑ Y → B X ⊑ B Y) : lfp B = B (lfp B) :=
  within_antisymm (lfp_fold hB) (lfp_unfold hB)

/-- The lift of a recursive type is the recursive type one level up [16.4]. -/
theorem lift_lfp (B : Value α → Value α) : lift (lfp B) = lfp (fun X => lift (B (lower X))) := by
  ext w; constructor
  · intro h T hT
    have hw := h (lower T) (lift_within_iff.mp hT)
    simpa [lower] using hw
  · intro h S hS
    have hS' : lift (B (lower (lift S))) ⊑ lift S := by rw [lower_lift]; exact lift_mono hS
    exact h (lift S) hS'

/-- Folding a recursive type stays within `T` when folding one more layer does [16.5]. -/
theorem fold_lfp_sound {F T : Value α} {B : Value α → Value α}
    (hStep : ∀ X : Value α, fold F X ⊑ T → fold F (B X) ⊑ T) : fold F (lfp B) ⊑ T := by
  let P : Value α := fun w => foldTuple F w ⊑ T
  have hP : fold F P ⊑ T := by rintro r ⟨w, hw, hr⟩; exact hw r hr
  have hBP : B P ⊑ P := fun w hw r hr => hStep P hP r ⟨w, hw, hr⟩
  rintro r ⟨w, hw, hr⟩
  exact lfp_induction hBP w hw r hr

end Nagelfluh
