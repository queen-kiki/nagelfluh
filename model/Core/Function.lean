import Core.Continuous

/-!
# Functions

A function is a value like any other: a set of steps. A step `[u₁ .. uₖ] => b` says "given all
of `u₁ .. uₖ`, `b` is among the answers".

| written | here | its tuples |
|---|---|---|
| `(x :: D) => e` | `lambda (lower D) f` | the steps with inputs in `lower D`, output in `f` of them |
| `(x :: A) -> B x` | `lambda A B` | the same former, its domain on the level it is written |
| `F X` | `app F X` | the outputs of the tuples of `F` whose inputs are all in `X` |

`lambda A f` takes its domain `A` on the level of the arguments. The lambda of the surface
writes the domain one level up, as a type; the arrow writes it as it is. They are one former.

Application has one reading: a step applies when everything it asks for is in the argument. Only
a function applies. A name, a box and a tuple of functions apply to nothing: a tuple of
functions is a record, not a function. Giving two functions the same argument is written with a
lambda (`pairing`).

SPEC section 12.
-/

namespace Nagelfluh

universe u
variable {α : Type u}

/-! ## Lambda -/

/-- The function with domain `A` and body `f`: every step that asks for something, all of it in
`A`, and answers with a tuple of `f` of what it asked for [12.1]. -/
def lambda (A : Value α) (f : Value α → Value α) : Value α :=
  fun w => ∃ β b, w = [Atom.step β b] ∧ β ≠ [] ∧ ofList β ⊑ A ∧ f (ofList β) b

theorem lambda_step {A : Value α} {f : Value α → Value α} {β : List (Tuple α)} {b : Tuple α} :
    lambda A f [Atom.step β b] ↔ β ≠ [] ∧ ofList β ⊑ A ∧ f (ofList β) b := by
  constructor
  · rintro ⟨β', b', e, h⟩
    simp at e
    obtain ⟨rfl, rfl⟩ := e
    exact h
  · intro h; exact ⟨β, b, rfl, h⟩

/-- A wider domain and a bigger body make a bigger function [12.3]. -/
theorem lambda_mono {A A' : Value α} {f f' : Value α → Value α} (hA : A ⊑ A')
    (hf : ∀ X, f X ⊑ f' X) : lambda A f ⊑ lambda A' f' := by
  rintro _ ⟨β, b, rfl, hne, hβ, hb⟩
  exact ⟨β, b, rfl, hne, within_trans hβ hA, hf _ b hb⟩

/-- The lift of a function is the function one level up: its domain lifted, its body lifted.
No condition on the domain [12.4]. -/
theorem lift_lambda (A : Value α) (f : Value α → Value α) :
    lift (lambda A f) = lambda (lift A) (fun X => lift (f (lower X))) := by
  ext w; constructor
  · rintro ⟨β, b, hw, hne, hA, hb⟩
    refine ⟨β.map liftT, liftT b, ?_, by simpa using hne, ?_, ?_⟩
    · rw [lowerT_eq_iff.mp hw, liftT_step]
    · rw [← lift_ofList]; exact lift_mono hA
    · show f (lower (ofList (β.map liftT))) (lowerT (liftT b))
      rw [← lift_ofList, lower_lift, lowerT_liftT]; exact hb
  · rintro ⟨β, b, rfl, hne, hA, hb⟩
    refine ⟨β.map lowerT, lowerT b, lowerT_step β b, by simpa using hne, ?_, ?_⟩
    · rw [← lower_ofList]
      have h := lower_mono hA
      rwa [lower_lift] at h
    · rw [← lower_ofList]; exact hb

/-- A lambda is continuous in whatever its domain and its body depend on [12.16]. -/
theorem Cont_lambda {A : Value α → Value α} {Φ : Value α → Value α → Value α}
    (hA : Cont A) (hΦ : ∀ Y, Cont (fun X => Φ X Y)) : Cont (fun X => lambda (A X) (Φ X)) := by
  intro X w; constructor
  · rintro ⟨β, b, rfl, hne, hβ, hb⟩
    obtain ⟨γ₁, h₁, hAβ⟩ := hA.finite_all X β hβ
    obtain ⟨γ₂, h₂, hΦb⟩ := (hΦ (ofList β) X b).mp hb
    exact ⟨γ₁ ++ γ₂, ofList_append_within h₁ h₂, β, b, rfl, hne,
      within_trans hAβ (hA.mono (ofList_append_left γ₁ γ₂)),
      (hΦ (ofList β)).mono (ofList_append_right γ₁ γ₂) b hΦb⟩
  · rintro ⟨γ, hγ, β, b, rfl, hne, hβ, hb⟩
    exact ⟨β, b, rfl, hne, within_trans hβ (hA.mono hγ), (hΦ (ofList β)).mono hγ b hb⟩

/-! ## Application -/

/-- `F X`: the output of every step of `F` whose inputs are all in `X` [12.2]. -/
def app (F X : Value α) : Value α :=
  fun r => ∃ β, F [Atom.step β r] ∧ ofList β ⊑ X

/-- Bigger function, bigger argument, bigger result [12.5]. -/
theorem app_mono {F F' X X' : Value α} (hF : F ⊑ F') (hX : X ⊑ X') : app F X ⊑ app F' X' := by
  rintro r ⟨β, hw, hin⟩
  exact ⟨β, hF _ hw, within_trans hin hX⟩

/-- `(F | G) X = F X | G X` [12.6] -/
theorem app_sum (F G X : Value α) : app (F ⊔ G) X = app F X ⊔ app G X := by
  ext r; constructor
  · rintro ⟨β, hw | hw, h⟩
    · exact Or.inl ⟨β, hw, h⟩
    · exact Or.inr ⟨β, hw, h⟩
  · rintro (⟨β, hw, h⟩ | ⟨β, hw, h⟩)
    · exact ⟨β, Or.inl hw, h⟩
    · exact ⟨β, Or.inr hw, h⟩

/-- `! X = !` [12.6] -/
theorem nothing_app (X : Value α) : app nothing X = nothing := by
  ext r; constructor
  · rintro ⟨_, h, _⟩; exact h
  · intro h; exact h.elim

/-- A name is not a function: `x@n X = !` [12.7]. -/
theorem leaf_app (x : α) (n : Int) (X : Value α) : app (leaf x n) X = nothing := by
  ext r; constructor
  · rintro ⟨β, hw, _⟩; cases hw
  · intro h; exact h.elim

/-- A box is not a function [12.7]. -/
theorem box_app (l : Option α) (a X : Value α) : app (box l a) X = nothing := by
  ext r; constructor
  · rintro ⟨β, ⟨u, _, e⟩, _⟩; cases e
  · intro h; exact h.elim

/-- `()` is not a function [12.7]. -/
theorem unit_app (X : Value α) : app unit X = nothing := by
  ext r; constructor
  · rintro ⟨β, hw, _⟩; cases hw
  · intro h; exact h.elim

/-- A tuple of two functions is not a function: it applies to nothing [12.8]. -/
theorem tuple_app {F G : Value α} (hF : ∀ w, F w → w ≠ []) (hG : ∀ w, G w → w ≠ [])
    (X : Value α) : app (F ⋅ G) X = nothing := by
  ext r; constructor
  · rintro ⟨β, ⟨u, v, hu, hv, e⟩, _⟩
    have hlen := congrArg List.length e
    have h₁ := List.length_pos_iff.mpr (hF u hu)
    have h₂ := List.length_pos_iff.mpr (hG v hv)
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  · intro h; exact h.elim

/-- `lift (F X) = (lift F) (lift X)` [12.9] -/
theorem lift_app (F X : Value α) : lift (app F X) = app (lift F) (lift X) := by
  ext r; constructor
  · rintro ⟨β, hw, hin⟩
    refine ⟨β.map liftT, ?_, by rw [← lift_ofList]; exact lift_mono hin⟩
    have e : [Atom.step (β.map liftT) r] = liftT [Atom.step β (lowerT r)] := by
      rw [liftT_step, liftT_lowerT]
    show F (lowerT [Atom.step (β.map liftT) r])
    rw [e, lowerT_liftT]; exact hw
  · rintro ⟨β, hw, hin⟩
    have hw' : F (lowerT [Atom.step β r]) := hw
    rw [lowerT_step] at hw'
    refine ⟨β.map lowerT, hw', ?_⟩
    rw [← lower_ofList]
    have h := lower_mono hin
    rwa [lower_lift] at h

/-- [12.16] -/
theorem Cont_app {f g : Value α → Value α} (hf : Cont f) (hg : Cont g) :
    Cont (fun X => app (f X) (g X)) := by
  intro X r; constructor
  · rintro ⟨β₀, hw, hin⟩
    obtain ⟨β₁, h₁, hfw⟩ := (hf X _).mp hw
    obtain ⟨β₂, h₂, hg'⟩ := hg.finite_all X β₀ hin
    exact ⟨β₁ ++ β₂, ofList_append_within h₁ h₂, β₀,
      hf.mono (ofList_append_left β₁ β₂) _ hfw,
      within_trans hg' (hg.mono (ofList_append_right β₁ β₂))⟩
  · rintro ⟨β, hβ, β₀, hw, hin⟩
    exact ⟨β₀, hf.mono hβ _ hw, within_trans hin (hg.mono hβ)⟩

/-! ## Applying a lambda -/

/-- `b`, or `!` when `a` is `!` [12.10]. -/
def guarded (a b : Value α) : Value α := fun w => Inhabited a ∧ b w

theorem guarded_of_inhabited {a : Value α} (h : Inhabited a) (b : Value α) : guarded a b = b := by
  ext w; exact ⟨fun hw => hw.2, fun hw => ⟨h, hw⟩⟩

theorem guarded_nothing (b : Value α) : guarded nothing b = nothing := by
  ext w; constructor
  · rintro ⟨⟨_, h⟩, _⟩; exact h
  · intro h; exact h.elim

/-- Applying a function runs its body on the part of the argument in its domain, as one whole
value; when nothing of the argument is in the domain the result is `!` [12.10]. -/
theorem app_lambda {f : Value α → Value α} (hf : Cont f) (A X : Value α) :
    app (lambda A f) X = guarded (X ⊓ A) (f (X ⊓ A)) := by
  ext r; constructor
  · rintro ⟨β, hl, hin⟩
    obtain ⟨hne, hA, hb⟩ := lambda_step.mp hl
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil β hne
    exact ⟨⟨u, hin u hu, hA u hu⟩, hf.mono (fun v hv => ⟨hin v hv, hA v hv⟩) r hb⟩
  · rintro ⟨⟨u, hXu, hAu⟩, hr⟩
    obtain ⟨β, hβ, hb⟩ := (hf _ r).mp hr
    refine ⟨u :: β, lambda_step.mpr ⟨by simp, ?_, ?_⟩, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hAu
      · exact (hβ v hv).2
    · exact hf.mono (fun v hv => List.mem_cons_of_mem u hv) r hb
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hXu
      · exact (hβ v hv).1

/-- The identity on `A` keeps the part of the argument in `A`: `e :: T` as a term [12.11]. -/
theorem app_identity (A X : Value α) : app (lambda A fun x => x) X = X ⊓ A := by
  rw [app_lambda Cont_id]
  ext w; exact ⟨fun h => h.2, fun h => ⟨⟨w, h⟩, h⟩⟩

/-- Every step of `F` asks for something [12.12]. -/
def Strict (F : Value α) : Prop := ∀ β b, F [Atom.step β b] → β ≠ []

/-- [12.12] -/
theorem lambda_strict (A : Value α) (f : Value α → Value α) : Strict (lambda A f) :=
  fun _ _ h => (lambda_step.mp h).1

/-- `F` holds nothing but single steps: it is a function and nothing else [12.12]. -/
def SingleSteps (F : Value α) : Prop := ∀ w, F w → ∃ β b, w = [Atom.step β b]

/-- [12.12] -/
theorem lambda_singleSteps (A : Value α) (f : Value α → Value α) : SingleSteps (lambda A f) :=
  fun _ ⟨β, b, e, _⟩ => ⟨β, b, e⟩

/-- A function that always asks for something answers nothing to `!` [12.13]. -/
theorem app_nothing {F : Value α} (hF : Strict F) : app F nothing = nothing := by
  ext r; constructor
  · rintro ⟨β, hw, hin⟩
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil β (hF β r hw)
    exact hin u hu
  · intro h; exact h.elim

/-- `((x :: D) => f x) ! = !` [12.13] -/
theorem app_lambda_nothing (A : Value α) (f : Value α → Value α) :
    app (lambda A f) nothing = nothing :=
  app_nothing (lambda_strict A f)

/-- A function in a record comes out as it went in [12.14]. -/
theorem fn_in_record (l : α) (F X : Value α) : app (get l (field l F)) X = app F X := by
  rw [get_field]

/-! ## Pairing -/

/-- Two functions given the same argument, `x => (F x, G x)` on the domain `A`. It is written
with a lambda; the pair `(F, G)` itself is not a function [12.15]. -/
def pairing (A F G : Value α) : Value α := lambda A fun X => app F X ⋅ app G X

/-- Pairing applies both: `(pairing A F G) X = (F X, G X)` on the part of `X` in `A` [12.15]. -/
theorem app_pairing (A F G X : Value α) :
    app (pairing A F G) X = guarded (X ⊓ A) (app F (X ⊓ A) ⋅ app G (X ⊓ A)) :=
  app_lambda (Cont_tuple (Cont_app (Cont_const F) Cont_id) (Cont_app (Cont_const G) Cont_id)) A X

end Nagelfluh
