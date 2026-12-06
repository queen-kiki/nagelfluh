import Core.Terminates

/-!
# A type error: the run drops something

A value that does not fit is not an error in the rules of `Terminates.lean`: it is cut down to
the part that fits, and what is left may be `!`. This file says where a run does that.

A run drops something (`Drops e ρ`) when, somewhere in it,

- an argument does not fit the domain of the function it is given to,
- the result of a restricted function does not fit its result type,
- a value does not fit the type it is ascribed,
- something other than a function is applied,
- a part is taken of something that has no such part, or an operation on data is given
  something that is not data.

`lost t v` is the one test behind the first three: fitting `v` at `t` loses a part of `v`.
Nothing is never lost, and a function is never lost at a function type: it is restricted, and
the loss shows when it is applied.

Moving a program and its values by the same number of levels moves no drop (`drops_shift_iff`):
a program one level up, on values one level up, drops something exactly when the program does.
-/

namespace Nagelfluh.Run

variable {δ : Type}

/-! ## What fitting loses -/

/-- Fitting the value `v` at the type `t` loses a part of `v`. -/
def lost : Val δ → Val δ → Bool
  | _, .nothing => false
  | .leaf _, .leaf _ => false
  | .pair σ ρ, .pair a b => lost σ a || lost ρ b
  | .box σ, .box a => lost σ a
  | .clo _ _ _, .clo _ _ _ => false
  | .clo _ _ _, .cast _ _ => false
  | .cast _ _, .clo _ _ _ => false
  | .cast _ _, .cast _ _ => false
  | _, _ => true

/-- Taking the first or second part of `v` loses it: `v` is neither a pair nor nothing. -/
def Val.lostPair : Val δ → Bool
  | .pair _ _ => false
  | .nothing => false
  | _ => true

/-- Opening `v` loses it: `v` is neither a box nor nothing. -/
def Val.lostBox : Val δ → Bool
  | .box _ => false
  | .nothing => false
  | _ => true

/-- An operation on data loses an argument: neither is nothing, and one is not data. -/
def lostPrim : Val δ → Val δ → Bool
  | .nothing, _ => false
  | _, .nothing => false
  | .leaf _, .leaf _ => false
  | _, _ => true

/-- The parts of a term that are run in the same environment as the term. -/
def Term.parts : Term δ → List (Term δ)
  | .var _ => []
  | .leaf _ => []
  | .pair a b => [a, b]
  | .fst e => [e]
  | .snd e => [e]
  | .box e => [e]
  | .unbox e => [e]
  | .prim _ a b => [a, b]
  | .ascribe e T => [e, T]
  | .define v _ => [v]
  | .lam D _ => [D]
  | .arrow a b => [a, b]
  | .app f a => [f, a]
  | .fold f a => [f, a]
  | .moved _ e => [e]

theorem lost_nothing (t : Val δ) : lost t (.nothing : Val δ) = false := by
  cases t <;> rfl

variable [Levels δ]

theorem lost_shiftV (k : Int) (t : Val δ) :
    ∀ v : Val δ, lost (shiftV k t) (shiftV k v) = lost t v := by
  induction t with
  | pair σ ρ ih₁ ih₂ =>
    intro v
    cases v with
    | pair a b => show (lost _ _ || lost _ _) = (lost σ a || lost ρ b); rw [ih₁ a, ih₂ b]
    | _ => rfl
  | box σ ih =>
    intro v
    cases v with
    | box a => exact ih a
    | _ => rfl
  | nothing => intro v; cases v <;> rfl
  | leaf d => intro v; cases v <;> rfl
  | clo d e ρ _ _ => intro v; cases v <;> rfl
  | cast g t _ _ => intro v; cases v <;> rfl

theorem lostPair_shiftV (k : Int) (v : Val δ) : (shiftV k v).lostPair = v.lostPair := by
  cases v <;> rfl

theorem lostBox_shiftV (k : Int) (v : Val δ) : (shiftV k v).lostBox = v.lostBox := by
  cases v <;> rfl

theorem lostPrim_shiftV (k : Int) (x y : Val δ) :
    lostPrim (shiftV k x) (shiftV k y) = lostPrim x y := by
  cases x <;> cases y <;> rfl

theorem parts_shift (k : Int) (e : Term δ) :
    (e.shift k).parts = e.parts.map (Term.shift k) := by
  cases e <;> rfl

/-! ## Where a run drops something -/

mutual
  /-- `Drops e ρ`: the run of `e` in the environment `ρ` drops something. -/
  inductive Drops : Term δ → Val δ → Prop
    /-- A part of the term drops something. -/
    | part {e e' : Term δ} {ρ : Val δ} : e' ∈ e.parts → Drops e' ρ → Drops e ρ
    | fst {e : Term δ} {ρ v : Val δ} : Eval e ρ v → v.lostPair = true → Drops (.fst e) ρ
    | snd {e : Term δ} {ρ v : Val δ} : Eval e ρ v → v.lostPair = true → Drops (.snd e) ρ
    | unbox {e : Term δ} {ρ v : Val δ} : Eval e ρ v → v.lostBox = true → Drops (.unbox e) ρ
    | prim {o : δ → δ → δ} {a b : Term δ} {ρ x y : Val δ} :
        Eval a ρ x → Eval b ρ y → lostPrim x y = true → Drops (.prim o a b) ρ
    /-- The value does not fit the type it is ascribed. -/
    | ascribe {e T : Term δ} {ρ v t : Val δ} :
        Eval e ρ v → Eval T ρ t → lost t v = true → Drops (.ascribe e T) ρ
    | define {v e : Term δ} {ρ x : Val δ} :
        Eval v ρ x → Drops e (.pair x ρ) → Drops (.define v e) ρ
    | app {f a : Term δ} {ρ fv av : Val δ} :
        Eval f ρ fv → Eval a ρ av → DropsApply fv av → Drops (.app f a) ρ
    | fold {f a : Term δ} {ρ fv av : Val δ} :
        Eval f ρ fv → Eval a ρ av → DropsFold fv av → Drops (.fold f a) ρ
  /-- `DropsApply f a`: applying `f` to `a` drops something. -/
  inductive DropsApply : Val δ → Val δ → Prop
    /-- The argument does not fit the domain. -/
    | fn_arg {f a : Val δ} : f.isFun = true → lost f.dom a = true → DropsApply f a
    | fn_run {f a : Val δ} : f.isFun = true → DropsRun f (fit f.dom a) → DropsApply f a
    | pair_left {u v a : Val δ} : DropsApply u a → DropsApply (.pair u v) a
    | pair_right {u v a : Val δ} : DropsApply v a → DropsApply (.pair u v) a
    /-- Data is applied: the argument is dropped. -/
    | leaf {d : δ} {a : Val δ} : a ≠ .nothing → DropsApply (.leaf d) a
    | box {u a : Val δ} : a ≠ .nothing → DropsApply (.box u) a
  /-- `DropsRun f p`: the function `f` on the parameter `p` drops something. -/
  inductive DropsRun : Val δ → Val δ → Prop
    | clo {d : Val δ} {e : Term δ} {ρ p : Val δ} :
        p ≠ .nothing → Drops e (.pair p ρ) → DropsRun (.clo d e ρ) p
    | cast_fn {g t p : Val δ} : DropsApply g p → DropsRun (.cast g t) p
    | cast_type {g t p : Val δ} : DropsRun t p → DropsRun (.cast g t) p
    /-- The result does not fit the result type. -/
    | cast_result {g t p r s : Val δ} :
        Apply g p r → Run t p s → lost s r = true → DropsRun (.cast g t) p
  /-- `DropsFold f v`: folding `v` with `f` drops something. -/
  inductive DropsFold : Val δ → Val δ → Prop
    | box_inside {f u : Val δ} : DropsFold f u → DropsFold f (.box u)
    | box_apply {f u x : Val δ} : Fold f u x → DropsApply f (.box x) → DropsFold f (.box u)
    | pair_left {f u v : Val δ} : DropsFold f u → DropsFold f (.pair u v)
    | pair_right {f u v : Val δ} : DropsFold f v → DropsFold f (.pair u v)
end

/-! ## Moving levels moves no drop -/

mutual
  theorem Drops.shift (k : Int) {e : Term δ} {ρ : Val δ} (h : Drops e ρ) :
      Drops (e.shift k) (shiftV k ρ) :=
    match e, ρ, h with
    | _, _, .part hm h₁ =>
      Drops.part (by rw [parts_shift]; exact List.mem_map_of_mem hm) (Drops.shift k h₁)
    | _, _, .fst h₁ hl => Drops.fst (Eval.shift k h₁) (by rw [lostPair_shiftV]; exact hl)
    | _, _, .snd h₁ hl => Drops.snd (Eval.shift k h₁) (by rw [lostPair_shiftV]; exact hl)
    | _, _, .unbox h₁ hl => Drops.unbox (Eval.shift k h₁) (by rw [lostBox_shiftV]; exact hl)
    | _, _, .prim h₁ h₂ hl =>
      Drops.prim (Eval.shift k h₁) (Eval.shift k h₂) (by rw [lostPrim_shiftV]; exact hl)
    | _, _, .ascribe h₁ h₂ hl =>
      Drops.ascribe (Eval.shift k h₁) (Eval.shift k h₂) (by rw [lost_shiftV]; exact hl)
    | _, _, .define h₁ h₂ => Drops.define (Eval.shift k h₁) (Drops.shift k h₂)
    | _, _, .app h₁ h₂ h₃ =>
      Drops.app (Eval.shift k h₁) (Eval.shift k h₂) (DropsApply.shift k h₃)
    | _, _, .fold h₁ h₂ h₃ =>
      Drops.fold (Eval.shift k h₁) (Eval.shift k h₂) (DropsFold.shift k h₃)
  termination_by structural h
  theorem DropsApply.shift (k : Int) {f a : Val δ} (h : DropsApply f a) :
      DropsApply (shiftV k f) (shiftV k a) :=
    match f, a, h with
    | _, _, .fn_arg hf hl =>
      DropsApply.fn_arg (by rw [isFun_shiftV]; exact hf)
        (by rw [dom_shiftV, lost_shiftV]; exact hl)
    | _, _, .fn_run hf h₁ =>
      DropsApply.fn_run (by rw [isFun_shiftV]; exact hf)
        (by rw [dom_shiftV, fit_shiftV]; exact DropsRun.shift k h₁)
    | _, _, .pair_left h₁ => DropsApply.pair_left (DropsApply.shift k h₁)
    | _, _, .pair_right h₁ => DropsApply.pair_right (DropsApply.shift k h₁)
    | _, _, .leaf hne => DropsApply.leaf (fun e => hne (shiftV_eq_nothing.mp e))
    | _, _, .box hne => DropsApply.box (fun e => hne (shiftV_eq_nothing.mp e))
  termination_by structural h
  theorem DropsRun.shift (k : Int) {f p : Val δ} (h : DropsRun f p) :
      DropsRun (shiftV k f) (shiftV k p) :=
    match f, p, h with
    | _, _, .clo hne h₁ =>
      DropsRun.clo (fun e => hne (shiftV_eq_nothing.mp e)) (Drops.shift k h₁)
    | _, _, .cast_fn h₁ => DropsRun.cast_fn (DropsApply.shift k h₁)
    | _, _, .cast_type h₁ => DropsRun.cast_type (DropsRun.shift k h₁)
    | _, _, .cast_result h₁ h₂ hl =>
      DropsRun.cast_result (Apply.shift k h₁) (Run.shift k h₂)
        (by rw [lost_shiftV]; exact hl)
  termination_by structural h
  theorem DropsFold.shift (k : Int) {f v : Val δ} (h : DropsFold f v) :
      DropsFold (shiftV k f) (shiftV k v) :=
    match f, v, h with
    | _, _, .box_inside h₁ => DropsFold.box_inside (DropsFold.shift k h₁)
    | _, _, .box_apply h₁ h₂ => DropsFold.box_apply (Fold.shift k h₁) (DropsApply.shift k h₂)
    | _, _, .pair_left h₁ => DropsFold.pair_left (DropsFold.shift k h₁)
    | _, _, .pair_right h₁ => DropsFold.pair_right (DropsFold.shift k h₁)
  termination_by structural h
end

/-- A program moved `k` levels, on values moved `k` levels, drops something exactly when the
program does. -/
theorem drops_shift_iff (k : Int) (e : Term δ) (ρ : Val δ) :
    Drops (e.shift k) (shiftV k ρ) ↔ Drops e ρ := by
  constructor
  · intro h
    have h' := Drops.shift (-k) h
    rwa [Term.shift_shift, Int.add_right_neg, Term.shift_zero, shiftV_cancel] at h'
  · exact Drops.shift k

/-! ## Two runs -/

theorem not_drops_leaf (d : δ) (ρ : Val δ) : ¬ Drops (.leaf d) ρ := by
  intro h
  cases h with
  | part hm _ => simp [Term.parts] at hm

theorem not_drops_var (i : Nat) (ρ : Val δ) : ¬ Drops (.var i) ρ := by
  intro h
  cases h with
  | part hm _ => simp [Term.parts] at hm

/-- A function given where data is wanted is dropped. -/
theorem function_for_data_drops (d : δ) (body D e : Term δ) (ρ : Val δ) :
    Drops (.app (.lam (.leaf d) body) (.lam D e)) ρ := by
  obtain ⟨_, hD⟩ := terminates D ρ
  exact Drops.app (Eval.lam (Eval.leaf d ρ)) (Eval.lam hD) (DropsApply.fn_arg rfl rfl)

/-- The identity on data, given data, drops nothing. -/
theorem identity_keeps (d d' : δ) (ρ : Val δ) :
    ¬ Drops (.app (.lam (.leaf d) (.var 0)) (.leaf d')) ρ := by
  intro h
  cases h with
  | part hm h₁ =>
    simp only [Term.parts, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl
    · cases h₁ with
      | part hm' h₂ =>
        simp only [Term.parts, List.mem_cons, List.mem_nil_iff, or_false] at hm'
        subst hm'
        exact not_drops_leaf _ _ h₂
    · exact not_drops_leaf _ _ h₁
  | app hf ha h₃ =>
    cases hf with
    | lam hd =>
      cases hd
      cases ha
      cases h₃ with
      | fn_arg _ hl => simp [Val.dom, lost] at hl
      | fn_run _ hr =>
        cases hr with
        | clo _ hb => exact not_drops_var _ _ hb

end Nagelfluh.Run
