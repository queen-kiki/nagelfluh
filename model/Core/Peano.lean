import Core.Fold

/-!
# Counting with `fold`

A number as a value is a chain of labelled boxes: `z: ()` is zero and `s: n` is the number
after `n`. Folding such a chain with the handler

```text
((_ :: z: ()) => Z)  |  ((x :: s: D) => F x.s)
```

applies `F` once per `s`, starting from `Z` (`fold_numeral`). `D` is a type that holds the
results, such as `Any` when they are data. The numbers form the recursive type
`NatTree = μX. z: () | s: X`, and folding all of `NatTree` stays within any `T` that holds `Z`
and is closed under `F` (`fold_NatTree_sound`): that is how a loop of unknown length is checked.

Labels have no level, so a number is on every level: it is its own lift.

SPEC section 19.
-/

namespace Nagelfluh

universe u
variable {α : Type u}

/-- The number `k`: `z: ()` under `k` boxes labelled `s` [19.1]. -/
def numeral (z s : α) : Nat → Tuple α
  | 0 => [Atom.box (some z) []]
  | k + 1 => [Atom.box (some s) (numeral z s k)]

/-- `μX. z: () | s: X`: every number [19.1]. -/
def NatTree (z s : α) : Value α := lfp fun X => field z unit ⊔ field s X

/-- `F` applied `k` times to `Z` [19.3]. -/
def iterate (F Z : Value α) : Nat → Value α
  | 0 => Z
  | k + 1 => app F (iterate F Z k)

/-- The handler that counts: `Z` at `z: ()`, and `F` of what is under an `s`, taken from `D` [19.2]. -/
def counter (z s : α) (D F Z : Value α) : Value α :=
  lambda (field z unit) (fun _ => Z) ⊔
    lambda (field s D) (fun X => app F (unbox (some s) X))

/-- What starts in `D` and stays in `D` under `F` is in `D` after any number of steps [19.3]. -/
theorem iterate_within {F Z D : Value α} (hZ : Z ⊑ D) (hD : app F D ⊑ D) :
    ∀ k, iterate F Z k ⊑ D
  | 0 => hZ
  | k + 1 => within_trans (app_mono (within_refl F) (iterate_within hZ hD k)) hD

theorem liftT_numeral (z s : α) : ∀ k, liftT (numeral z s k) = numeral z s k
  | 0 => by simp [numeral, liftT_box]
  | k + 1 => by simp [numeral, liftT_box, liftT_numeral z s k]

/-- [19.2] -/
theorem counter_zero {z s : α} (h : z ≠ s) (D F Z : Value α) :
    app (counter z s D F Z) (field z unit) = Z := by
  unfold counter
  rw [app_sum, app_lambda (Cont_const Z),
    app_lambda (Cont_app (Cont_const F) (Cont_unbox (some s) Cont_id)), meet_idem,
    box_meet_box_ne (by simpa using h), guarded_nothing, sum_nothing,
    guarded_of_inhabited ⟨[Atom.box (some z) []], [], rfl, rfl⟩]

/-- [19.2] -/
theorem counter_succ {z s : α} (h : z ≠ s) {F : Value α} (hF : Strict F) (Z : Value α)
    {X D : Value α} (hX : X ⊑ D) : app (counter z s D F Z) (field s X) = app F X := by
  unfold counter
  have hfit : field s X ⊓ field s D = field s X := (within_iff_meet _ _).mp (box_mono _ hX)
  rw [app_sum, app_lambda (Cont_const Z),
    app_lambda (Cont_app (Cont_const F) (Cont_unbox (some s) Cont_id)),
    box_meet_box_ne (by simpa using Ne.symm h), guarded_nothing, hfit, unbox_box, sum_comm,
    sum_nothing]
  ext r; constructor
  · exact fun hr => hr.2
  · intro hr
    refine ⟨?_, hr⟩
    by_cases hX' : Inhabited X
    · obtain ⟨v, hv⟩ := hX'; exact ⟨_, v, hv, rfl⟩
    · have hXn : X = nothing := by
        ext v; exact ⟨fun hv => (hX' ⟨v, hv⟩).elim, fun hv => hv.elim⟩
      rw [hXn, app_nothing hF] at hr
      exact hr.elim

/-- Folding the number `k` with the counting handler applies `F` to `Z`, `k` times, when the
results stay in the handler's domain `D` [19.3]. -/
theorem fold_numeral {z s : α} (h : z ≠ s) {F : Value α} (hF : Strict F) {Z D : Value α}
    (hZ : Z ⊑ D) (hD : app F D ⊑ D) :
    ∀ k, fold (counter z s D F Z) (single (numeral z s k)) = iterate F Z k
  | 0 => by
    rw [fold_single]
    simp only [numeral, foldTuple_one, foldAtom, foldTuple]
    exact counter_zero h D F Z
  | k + 1 => by
    have ih := fold_numeral h hF hZ hD k
    rw [fold_single] at ih
    rw [fold_single]
    simp only [numeral, foldTuple_one, foldAtom]
    rw [ih]
    exact counter_succ h hF Z (iterate_within hZ hD k)

theorem NatTree_step (z s : α) {X Y : Value α} (h : X ⊑ Y) :
    field z unit ⊔ field s X ⊑ field z unit ⊔ field s Y :=
  sum_mono (within_refl _) (box_mono _ h)

/-- Every number is in `NatTree` [19.1]. -/
theorem numeral_within_NatTree (z s : α) : ∀ k, single (numeral z s k) ⊑ NatTree z s
  | 0 => by
    intro w hw; cases hw
    exact lfp_unfold (NatTree_step z s) _ (Or.inl ⟨[], rfl, rfl⟩)
  | k + 1 => by
    intro w hw; cases hw
    exact lfp_unfold (NatTree_step z s) _
      (Or.inr ⟨numeral z s k, numeral_within_NatTree z s k _ rfl, rfl⟩)

/-- A number has type `NatTree`: numbers are on every level [19.1]. -/
theorem numeral_ofType_NatTree (z s : α) (k : Nat) : single (numeral z s k) ∷ NatTree z s := by
  unfold ofType; rw [lift_single, liftT_numeral]; exact numeral_within_NatTree z s k

/-- Folding all of `NatTree` with the counting handler stays within any `T` that holds `Z`, is
closed under `F`, and is within the handler's domain `D` [19.4]. -/
theorem fold_NatTree_sound {z s : α} (h : z ≠ s) {F : Value α} (hF : Strict F)
    {Z T D : Value α} (hZ : Z ⊑ T) (hStep : app F T ⊑ T) (hTD : T ⊑ D) :
    fold (counter z s D F Z) (NatTree z s) ⊑ T := by
  apply fold_lfp_sound
  intro X hX
  rw [fold_sum]
  refine sum_within.mpr ⟨?_, ?_⟩
  · refine within_trans (fold_box_within _ _ _) ?_
    rw [fold_unit, counter_zero h]; exact hZ
  · refine within_trans (fold_box_within _ _ _) ?_
    rw [counter_succ h hF Z (within_trans hX hTD)]
    exact within_trans (app_mono (within_refl F) hX) hStep

/-- One level up, `iterate` is `iterate` [19.5]. -/
theorem lift_iterate (F Z : Value α) : ∀ k, lift (iterate F Z k) = iterate (lift F) (lift Z) k
  | 0 => rfl
  | k + 1 => by simp only [iterate]; rw [lift_app, lift_iterate F Z k]

/-- A loop checks when its start has the type and one step keeps the type: `Z :: T` and
`(lift F) T ⊑ T` give `F^k Z :: T` for every `k` [19.5]. -/
theorem iterate_check {F Z T : Value α} (hZ : Z ∷ T) (hStep : app (lift F) T ⊑ T) :
    ∀ k, iterate F Z k ∷ T
  | 0 => hZ
  | k + 1 => by
    unfold ofType; rw [lift_iterate]
    have ih : iterate (lift F) (lift Z) k ⊑ T := by
      rw [← lift_iterate]; exact iterate_check hZ hStep k
    exact within_trans (app_mono (within_refl _) ih) hStep

end Nagelfluh
