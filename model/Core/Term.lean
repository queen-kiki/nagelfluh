import Core.Fold

/-!
# Terms: the whole language

A term is built from variables and constant values with ten formers. An environment gives a
value to every free variable; `e.eval ρ` is the value of `e` in `ρ`.

| written | here |
|---|---|
| a variable | `var i`, counted from the nearest binder |
| a constant | `const c` |
| `a, b`   `a \| b`   `a & b` | `tuple a b`   `sum a b`   `meet a b` |
| `{a}`   `l: a`   `unbox a`   `a.l`   `a.i`   `lift a` | `linear L a`: all that work tuple by tuple |
| `x = v; e` | `define v e` |
| `(x :: D) => e` | `lam (lowered D) e`: the domain is on the level of the argument |
| `f a` | `app f a` |
| `fold f a` | `fold f a` |

Four facts hold for every term, each proved by going through the formers once:

1. `Term.mono`: bigger environment, bigger value [20.3].
2. `Term.cont`: the value needs only a finite part of each variable [20.4]. This gives
   `Term.beta`: applying a lambda is running its body on the part of the argument in its
   domain [20.5].
3. `Term.eval_up`: the lift of the value is the value of the term one level up, in the
   environment one level up. An equality, for every term [20.8].
4. `Term.check`: so running `up e` on the types of its variables gives a type of its value
   [20.9].

`e :: T` as a term is `meet e (lowered T)`. `x = v; e` means `e` with `v` for `x`; it is a
former here only so that a term can say it.

SPEC section 20.
-/

namespace Nagelfluh

universe u
variable {α : Type u}

/-! ## Terms and their values -/

/-- A term [20.1]. -/
inductive Term (α : Type u) : Type u where
  | var (index : Nat)
  | const (value : Value α)
  | tuple (a b : Term α)
  | sum (a b : Term α)
  | meet (a b : Term α)
  | linear (former : Linear α) (a : Term α)
  | define (value body : Term α)
  | lam (domain body : Term α)
  | app (function argument : Term α)
  | fold (handler a : Term α)

/-- A value for every variable [20.1]. -/
abbrev Env (α : Type u) := Nat → Value α

/-- The environment inside a binder: the bound value first. -/
def Env.cons (X : Value α) (ρ : Env α) : Env α
  | 0 => X
  | n + 1 => ρ n

/-- The environment with variable `i` set to `X`. -/
def Env.set (ρ : Env α) (i : Nat) (X : Value α) : Env α := fun j => if j = i then X else ρ j

/-- The environment one level up. -/
def Env.up (ρ : Env α) : Env α := fun j => lift (ρ j)

theorem Env.cons_set (Y X : Value α) (ρ : Env α) (i : Nat) :
    Env.cons Y (ρ.set i X) = (Env.cons Y ρ).set (i + 1) X := by
  funext j; cases j <;> simp [Env.cons, Env.set]

theorem Env.cons_eq_set (X : Value α) (ρ : Env α) :
    Env.cons X ρ = (Env.cons nothing ρ).set 0 X := by
  funext j; cases j <;> simp [Env.cons, Env.set]

theorem Env.up_cons (X : Value α) (ρ : Env α) :
    Env.up (Env.cons X ρ) = Env.cons (lift X) (Env.up ρ) := by
  funext j; cases j <;> rfl

/-- The value of a term [20.1]. -/
def Term.eval : Term α → Env α → Value α
  | .var i, ρ => ρ i
  | .const c, _ => c
  | .tuple a b, ρ => a.eval ρ ⋅ b.eval ρ
  | .sum a b, ρ => a.eval ρ ⊔ b.eval ρ
  | .meet a b, ρ => a.eval ρ ⊓ b.eval ρ
  | .linear L a, ρ => L.run (a.eval ρ)
  | .define v e, ρ => e.eval (Env.cons (v.eval ρ) ρ)
  | .lam A e, ρ => lambda (A.eval ρ) (fun X => e.eval (Env.cons X ρ))
  | .app f a, ρ => Nagelfluh.app (f.eval ρ) (a.eval ρ)
  | .fold f a, ρ => Nagelfluh.fold (f.eval ρ) (a.eval ρ)

/-! ## The formers that work tuple by tuple, and the surface forms -/

/-- `{a}`, or `l: a` -/
abbrev Term.boxed (l : Option α) (a : Term α) : Term α := .linear (.boxing l) a
/-- `unbox a` -/
abbrev Term.unboxed (l : Option α) (a : Term α) : Term α := .linear (.unboxing l) a
/-- `a.l` -/
abbrev Term.lookup (l : α) (a : Term α) : Term α := .linear (.getting l) a
/-- `a.i` -/
abbrev Term.project (i : Nat) (a : Term α) : Term α := .linear (.projecting i) a
/-- `lift a` -/
abbrev Term.lifted (a : Term α) : Term α := .linear .lifting a
/-- `a` one level down. -/
abbrev Term.lowered (a : Term α) : Term α := .linear .lowering a
/-- `e :: T` as a term: the part of `e` that has type `T` [20.2]. -/
abbrev Term.ascribe (e T : Term α) : Term α := .meet e (.lowered T)
/-- `(x :: D) => e`, the domain written as a type [20.2]. -/
abbrev Term.fn (D e : Term α) : Term α := .lam (.lowered D) e

theorem Term.eval_lowered (a : Term α) (ρ : Env α) : a.lowered.eval ρ = lower (a.eval ρ) :=
  Linear.run_lowering _

theorem Term.eval_lifted (a : Term α) (ρ : Env α) : a.lifted.eval ρ = lift (a.eval ρ) :=
  Linear.run_lifting _

/-- `e :: T` keeps the tuples of `e` whose lift is in `T` [20.2]. -/
theorem Term.eval_ascribe (e T : Term α) (ρ : Env α) :
    (e.ascribe T).eval ρ = e.eval ρ ⊓ lower (T.eval ρ) := by
  show e.eval ρ ⊓ T.lowered.eval ρ = _
  rw [Term.eval_lowered]

/-! ## 1. Bigger environment, bigger value -/

/-- [20.3] -/
theorem Term.mono : ∀ (e : Term α) {ρ ρ' : Env α}, (∀ j, ρ j ⊑ ρ' j) → e.eval ρ ⊑ e.eval ρ'
  | .var j, _, _, h => h j
  | .const _, _, _, _ => within_refl _
  | .tuple a b, _, _, h => tuple_mono (a.mono h) (b.mono h)
  | .sum a b, _, _, h => sum_mono (a.mono h) (b.mono h)
  | .meet a b, _, _, h => meet_mono (a.mono h) (b.mono h)
  | .linear L a, _, _, h => L.run_mono (a.mono h)
  | .define v e, _, _, h => e.mono fun j => by
      cases j with
      | zero => exact v.mono h
      | succ j => exact h j
  | .lam A e, _, _, h => lambda_mono (A.mono h) fun _ => e.mono fun j => by
      cases j with
      | zero => exact within_refl _
      | succ j => exact h j
  | .app f a, _, _, h => app_mono (f.mono h) (a.mono h)
  | .fold f a, _, _, h => fold_mono (f.mono h) (a.mono h)

/-! ## 2. Continuity and beta -/

/-- A term is continuous in each of its variables [20.4]. -/
theorem Term.cont : ∀ (e : Term α) (ρ : Env α) (i : Nat), Cont (fun X => e.eval (ρ.set i X))
  | .var j, ρ, i => by
    by_cases h : j = i
    · have : (fun X : Value α => (Term.var j).eval (ρ.set i X)) = fun X => X := by
        funext X; simp [Term.eval, Env.set, h]
      rw [this]; exact Cont_id
    · have : (fun X : Value α => (Term.var j).eval (ρ.set i X)) = fun _ => ρ j := by
        funext X; simp [Term.eval, Env.set, h]
      rw [this]; exact Cont_const _
  | .const c, _, _ => Cont_const c
  | .tuple a b, ρ, i => Cont_tuple (a.cont ρ i) (b.cont ρ i)
  | .sum a b, ρ, i => Cont_sum (a.cont ρ i) (b.cont ρ i)
  | .meet a b, ρ, i => Cont_meet (a.cont ρ i) (b.cont ρ i)
  | .linear L a, ρ, i => L.cont (a.cont ρ i)
  | .define v e, ρ, i => by
    have h₁ : ∀ Y, Cont (fun X => e.eval (Env.cons Y (ρ.set i X))) := fun Y => by
      have : (fun X => e.eval (Env.cons Y (ρ.set i X)))
          = fun X => e.eval ((Env.cons Y ρ).set (i + 1) X) := by
        funext X; rw [Env.cons_set]
      rw [this]; exact e.cont (Env.cons Y ρ) (i + 1)
    have h₂ : ∀ X, Cont (fun Y => e.eval (Env.cons Y (ρ.set i X))) := fun X => by
      have : (fun Y => e.eval (Env.cons Y (ρ.set i X)))
          = fun Y => e.eval ((Env.cons nothing (ρ.set i X)).set 0 Y) := by
        funext Y; rw [Env.cons_eq_set]
      rw [this]; exact e.cont _ 0
    exact Cont_comp (F := fun X Y => e.eval (Env.cons Y (ρ.set i X))) h₁ h₂ (v.cont ρ i)
  | .lam A e, ρ, i => by
    have h : ∀ Y, Cont (fun X => e.eval (Env.cons Y (ρ.set i X))) := fun Y => by
      have : (fun X => e.eval (Env.cons Y (ρ.set i X)))
          = fun X => e.eval ((Env.cons Y ρ).set (i + 1) X) := by
        funext X; rw [Env.cons_set]
      rw [this]; exact e.cont (Env.cons Y ρ) (i + 1)
    exact Cont_lambda (A.cont ρ i) h
  | .app f a, ρ, i => Cont_app (f.cont ρ i) (a.cont ρ i)
  | .fold f a, ρ, i => Cont_fold (f.cont ρ i) (a.cont ρ i)

/-- The body of a binder is continuous in the bound variable. -/
theorem Term.cont_body (e : Term α) (ρ : Env α) : Cont (fun X => e.eval (Env.cons X ρ)) := by
  have : (fun X => e.eval (Env.cons X ρ)) = fun X => e.eval ((Env.cons nothing ρ).set 0 X) := by
    funext X; rw [Env.cons_eq_set]
  rw [this]; exact e.cont _ 0

/-- Beta: applying a lambda is running its body with the parameter standing for the part of
the argument in the domain, as one whole value; `!` when no part is [20.5]. -/
theorem Term.beta (A e a : Term α) (ρ : Env α) :
    (Term.app (.lam A e) a).eval ρ
      = guarded (a.eval ρ ⊓ A.eval ρ) (e.eval (Env.cons (a.eval ρ ⊓ A.eval ρ) ρ)) :=
  app_lambda (e.cont_body ρ) (A.eval ρ) (a.eval ρ)

/-- When all of the argument is in the domain, the body runs on all of it [20.6]. -/
theorem Term.beta_fits (A e a : Term α) (ρ : Env α) (hfit : a.eval ρ ⊑ A.eval ρ)
    (hne : Inhabited (a.eval ρ)) :
    (Term.app (.lam A e) a).eval ρ = e.eval (Env.cons (a.eval ρ) ρ) := by
  rw [Term.beta, (within_iff_meet _ _).mp hfit, guarded_of_inhabited hne]

/-- When none of the argument is in the domain, the result is `!` [20.6]. -/
theorem Term.beta_none (A e a : Term α) (ρ : Env α) (hnone : a.eval ρ ⊓ A.eval ρ = nothing) :
    (Term.app (.lam A e) a).eval ρ = nothing := by
  rw [Term.beta, hnone, guarded_nothing]

/-- A definition is not an application: `x = !; ()` is `()`, where `((x :: D) => ()) !` is
`!` [20.7]. -/
theorem Term.define_not_strict (ρ : Env α) :
    (Term.define (.const nothing) (.const unit)).eval ρ = unit := rfl

/-- [20.7] -/
theorem Term.app_lam_strict (A : Term α) (ρ : Env α) :
    (Term.app (.lam A (.const unit)) (.const nothing)).eval ρ = nothing :=
  app_lambda_nothing _ _

/-! ## 3. One level up -/

/-- `up e`: `e` with every constant lifted, and nothing else changed [20.8]. -/
def Term.up : Term α → Term α
  | .var i => .var i
  | .const c => .const (lift c)
  | .tuple a b => .tuple a.up b.up
  | .sum a b => .sum a.up b.up
  | .meet a b => .meet a.up b.up
  | .linear L a => .linear L a.up
  | .define v e => .define v.up e.up
  | .lam A e => .lam A.up e.up
  | .app f a => .app f.up a.up
  | .fold f a => .fold f.up a.up

/-- The term one level up, in the environment one level up, has the lifted value. For every
term, with no condition [20.8]. -/
theorem Term.eval_up : ∀ (e : Term α) (ρ : Env α), e.up.eval (Env.up ρ) = lift (e.eval ρ)
  | .var _, _ => rfl
  | .const _, _ => rfl
  | .tuple a b, ρ => by
    simp only [Term.up, Term.eval]; rw [a.eval_up ρ, b.eval_up ρ, lift_tuple]
  | .sum a b, ρ => by
    simp only [Term.up, Term.eval]; rw [a.eval_up ρ, b.eval_up ρ, lift_sum]
  | .meet a b, ρ => by
    simp only [Term.up, Term.eval]; rw [a.eval_up ρ, b.eval_up ρ, lift_meet]
  | .linear L a, ρ => by
    simp only [Term.up, Term.eval]; rw [a.eval_up ρ, L.lift_run]
  | .define v e, ρ => by
    simp only [Term.up, Term.eval]; rw [v.eval_up ρ, ← Env.up_cons, e.eval_up]
  | .lam A e, ρ => by
    simp only [Term.up, Term.eval]; rw [A.eval_up ρ, lift_lambda]
    congr 1; funext X
    rw [← e.eval_up, Env.up_cons, lift_lower]
  | .app f a, ρ => by
    simp only [Term.up, Term.eval]; rw [f.eval_up ρ, a.eval_up ρ, lift_app]
  | .fold f a, ρ => by
    simp only [Term.up, Term.eval]; rw [f.eval_up ρ, a.eval_up ρ, lift_fold]

/-- [20.8] -/
theorem Term.up_within (e : Term α) (ρ : Env α) : lift (e.eval ρ) ⊑ e.up.eval (Env.up ρ) := by
  rw [e.eval_up]; exact within_refl _

/-! ## 4. Checking -/

/-- Checking a term is running it one level up on the types of its variables: the result is a
type of its value [20.9]. -/
theorem Term.check (e : Term α) {ρ Γ : Env α} (h : ∀ j, ρ j ∷ Γ j) : e.eval ρ ∷ e.up.eval Γ := by
  unfold ofType; rw [← e.eval_up]; exact e.up.mono h

/-! ## Checking at any level -/

/-- `k` levels up [20.10]. -/
def liftN : Nat → Value α → Value α
  | 0, v => v
  | k + 1, v => lift (liftN k v)

/-- The term `k` levels up [20.10]. -/
def Term.upN : Nat → Term α → Term α
  | 0, e => e
  | k + 1, e => (Term.upN k e).up

/-- The term `k` levels up, on its variables `k` levels up, has its value `k` levels up [20.10]. -/
theorem Term.eval_upN (k : Nat) (e : Term α) (ρ : Env α) :
    (e.upN k).eval (fun j => liftN k (ρ j)) = liftN k (e.eval ρ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show ((e.upN k).up).eval (Env.up fun j => liftN k (ρ j)) = lift (liftN k (e.eval ρ))
    rw [Term.eval_up, ih]

/-- Checking at level `k`: run the term `k` levels up. For each variable give either its value
`k` levels up, which keeps it known, or any larger value on that level, which forgets it. The
result holds the value of the term `k` levels up.

Level 0 is running. Level 1 with the values forgotten is type checking. Level 2 with the types
forgotten too is checking a function that takes a type, for every type it may take. Once every
variable is forgotten the result no longer depends on any of them [20.10]. -/
theorem Term.check_level (k : Nat) (e : Term α) {ρ Γ : Env α}
    (h : ∀ j, liftN k (ρ j) ⊑ Γ j) : liftN k (e.eval ρ) ⊑ (e.upN k).eval Γ := by
  rw [← Term.eval_upN]; exact (e.upN k).mono h

/-! ## Generic over levels -/

/-- `F` holds the lift of each of its tuples: it does on types what it does on values [20.11]. -/
def LevelGeneric (F : Value α) : Prop := lift F ⊑ F

/-- A level-generic function can be called with a type, and that checks the call [20.11]. -/
theorem generic_check {F : Value α} (hF : LevelGeneric F) {X T : Value α} (h : X ∷ T) :
    app F X ∷ app F T := by
  unfold ofType; rw [lift_app]; exact app_mono hF h

/-- The identity on a domain that holds its own lift is level-generic [20.12]. -/
theorem identity_generic {A : Value α} (hA : lift A ⊑ A) : LevelGeneric (lambda A fun x => x) := by
  unfold LevelGeneric; rw [lift_lambda]
  exact lambda_mono hA fun X => by rw [lift_lower]; exact within_refl _

/-- The identity on `Any` is level-generic [20.12]. -/
theorem id_generic : LevelGeneric (lambda (anything : Value α) fun x => x) :=
  identity_generic (by rw [lift_anything]; exact within_refl _)

/-- Every constant of the term holds its own lift [20.12]. -/
def Term.Generic : Term α → Prop
  | .var _ => True
  | .const c => lift c ⊑ c
  | .tuple a b => a.Generic ∧ b.Generic
  | .sum a b => a.Generic ∧ b.Generic
  | .meet a b => a.Generic ∧ b.Generic
  | .linear _ a => a.Generic
  | .define v e => v.Generic ∧ e.Generic
  | .lam A e => A.Generic ∧ e.Generic
  | .app f a => f.Generic ∧ a.Generic
  | .fold f a => f.Generic ∧ a.Generic

/-- A generic term run on lifted variables holds the lift of its value [20.12]. With types for
the variables: a generic term checks itself, `e[env] :: e[types]`. -/
theorem Term.generic_within : ∀ (e : Term α), e.Generic → ∀ {ρ ρ' : Env α},
    (∀ j, lift (ρ j) ⊑ ρ' j) → lift (e.eval ρ) ⊑ e.eval ρ'
  | .var j, _, _, _, h => h j
  | .const _, g, _, _, _ => g
  | .tuple a b, g, _, _, h => by
    simp only [Term.eval]; rw [lift_tuple]
    exact tuple_mono (a.generic_within g.1 h) (b.generic_within g.2 h)
  | .sum a b, g, _, _, h => by
    simp only [Term.eval]; rw [lift_sum]
    exact sum_mono (a.generic_within g.1 h) (b.generic_within g.2 h)
  | .meet a b, g, _, _, h => by
    simp only [Term.eval]; rw [lift_meet]
    exact meet_mono (a.generic_within g.1 h) (b.generic_within g.2 h)
  | .linear L a, g, _, _, h => by
    simp only [Term.eval]; rw [L.lift_run]
    exact L.run_mono (a.generic_within g h)
  | .define v e, g, _, _, h => e.generic_within g.2 fun j => by
      cases j with
      | zero => exact v.generic_within g.1 h
      | succ j => exact h j
  | .lam A e, g, _, _, h => by
    simp only [Term.eval]; rw [lift_lambda]
    exact lambda_mono (A.generic_within g.1 h) fun X => e.generic_within g.2 fun j => by
      cases j with
      | zero => show lift (lower X) ⊑ X; rw [lift_lower]; exact within_refl _
      | succ j => exact h j
  | .app f a, g, _, _, h => by
    simp only [Term.eval]; rw [lift_app]
    exact app_mono (f.generic_within g.1 h) (a.generic_within g.2 h)
  | .fold f a, g, _, _, h => by
    simp only [Term.eval]; rw [lift_fold]
    exact fold_mono (f.generic_within g.1 h) (a.generic_within g.2 h)

/-- A generic term with every free variable `!` is level-generic [20.12]. -/
theorem Term.levelGeneric (e : Term α) (g : e.Generic) :
    LevelGeneric (e.eval fun _ => nothing) :=
  e.generic_within g fun _ => by rw [lift_nothing]; exact within_refl _

/-! ## Two examples -/

/-- A function sees its whole argument: `((x :: D) => x, x) a` is `a/D, a/D`, cross terms
included [20.13]. -/
theorem Term.dup_eval (A a : Term α) (ρ : Env α) :
    (Term.app (.lam A (.tuple (.var 0) (.var 0))) a).eval ρ
      = (a.eval ρ ⊓ A.eval ρ) ⋅ (a.eval ρ ⊓ A.eval ρ) := by
  rw [Term.beta]; ext w; constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    obtain ⟨u, _, hu, _, _⟩ := id h
    exact ⟨⟨u, hu⟩, h⟩

/-- A guard on the function is a guard on the result. -/
theorem guarded_app (P F X : Value α) : app (guarded P F) X = guarded P (app F X) := by
  ext r; constructor
  · rintro ⟨w, ⟨hP, hw⟩, h⟩; exact ⟨hP, w, hw, h⟩
  · rintro ⟨hP, w, hw, h⟩; exact ⟨w, ⟨hP, hw⟩, h⟩

/-- A function of two arguments, one at a time:
`((x :: D) => (y :: E) => x, y) a b` is `a/D, b/E` [20.14]. -/
theorem Term.curry_example (D E : Value α) (a b : Term α) (ρ : Env α) :
    (Term.app (.app (.lam (.const D) (.lam (.const E) (.tuple (.var 1) (.var 0)))) a) b).eval ρ
      = (a.eval ρ ⊓ D) ⋅ (b.eval ρ ⊓ E) := by
  show Nagelfluh.app
      ((Term.app (.lam (.const D) (.lam (.const E) (.tuple (.var 1) (.var 0)))) a).eval ρ)
      (b.eval ρ) = _
  rw [Term.beta, guarded_app]
  show guarded (a.eval ρ ⊓ D)
      (Nagelfluh.app (lambda E fun Y => (a.eval ρ ⊓ D) ⋅ Y) (b.eval ρ)) = _
  rw [app_lambda (Cont_tuple (Cont_const _) Cont_id)]
  ext w; constructor
  · rintro ⟨_, _, h⟩; exact h
  · intro h
    obtain ⟨u, v, hu, hv, _⟩ := id h
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, h⟩

end Nagelfluh
