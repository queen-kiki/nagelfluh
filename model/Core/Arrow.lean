import Core.Function
import Core.Universe

/-!
# What a function takes and gives; function types

`dom F` is everything `F` asks for and `cod F` everything it can answer, both on the level of
`F` itself.

A function type is a function: `(x :: A) -> B x` is `lambda A B`, the function that takes any
type within `A` and gives the type `B` of it. Typing a function is typing like everything else,
`lift F ⊑ lambda A B`. The arrow bounds from above: `F :: A -> B` says `F` asks only for values
of type `A` and answers only with values of type `B`. It does not say `F` answers all of `A`.

SPEC sections 13 and 14.
-/

namespace Nagelfluh

universe u
variable {α : Type u}

/-! ## `dom` and `cod` -/

/-- `dom F`: every tuple that `F` asks for [13.1]. -/
def dom (F : Value α) : Value α := fun u => ∃ β b, F [Atom.step β b] ∧ u ∈ β

/-- `cod F`: every tuple that `F` can answer [13.1]. -/
def cod (F : Value α) : Value α := fun r => ∃ β, F [Atom.step β r]

/-- [13.2] -/
theorem dom_sum (F G : Value α) : dom (F ⊔ G) = dom F ⊔ dom G := by
  ext u; constructor
  · rintro ⟨β, b, hw | hw, h⟩
    · exact Or.inl ⟨β, b, hw, h⟩
    · exact Or.inr ⟨β, b, hw, h⟩
  · rintro (⟨β, b, hw, h⟩ | ⟨β, b, hw, h⟩)
    · exact ⟨β, b, Or.inl hw, h⟩
    · exact ⟨β, b, Or.inr hw, h⟩

/-- [13.2] -/
theorem cod_sum (F G : Value α) : cod (F ⊔ G) = cod F ⊔ cod G := by
  ext r; constructor
  · rintro ⟨β, hw | hw⟩
    · exact Or.inl ⟨β, hw⟩
    · exact Or.inr ⟨β, hw⟩
  · rintro (⟨β, hw⟩ | ⟨β, hw⟩)
    · exact ⟨β, Or.inl hw⟩
    · exact ⟨β, Or.inr hw⟩

/-- A lambda asks only for what is in its domain [13.3]. -/
theorem dom_lambda_within (A : Value α) (f : Value α → Value α) : dom (lambda A f) ⊑ A := by
  rintro u ⟨β, b, hl, hu⟩
  exact (lambda_step.mp hl).2.1 u hu

/-- Whatever a function is given, its answer is in `cod` of it [13.4]. -/
theorem app_within_cod (F X : Value α) : app F X ⊑ cod F := by
  rintro r ⟨β, hw, _⟩; exact ⟨β, hw⟩

/-- Checking a call is making it one level up: `X :: T` gives `F X :: (lift F) T` [13.5]. -/
theorem app_check (F : Value α) {X T : Value α} (h : X ∷ T) : app F X ∷ app (lift F) T := by
  unfold ofType; rw [lift_app]; exact app_mono (within_refl _) h

/-! ## Fit -/

/-- When the type of an argument is within a domain written as a type, all of the argument
fits [13.6]. -/
theorem fits_of_type {X T D : Value α} (hX : X ∷ T) (hT : T ⊑ D) : X ⊑ lower D :=
  ofType_iff_within_lower.mp (ofType_mono hX hT)

/-! ## Function types -/

/-- `A -> B`: the arrow whose right side does not depend on the argument [14.1]. -/
def arrow (A B : Value α) : Value α := lambda A fun _ => B

/-- `F :: (x :: A) -> B x`, unfolded: every tuple of `F` is one step that asks for something,
only for values of type `A`, and answers with a value of type `B` of what it asked [14.2]. -/
theorem ofType_lambda {F A : Value α} {B : Value α → Value α} :
    F ∷ lambda A B ↔ ∀ w, F w → ∃ β b, w = [Atom.step β b] ∧ β ≠ [] ∧
      lift (ofList β) ⊑ A ∧ B (lift (ofList β)) (liftT b) := by
  rw [ofType_iff_within_lower]
  constructor
  · intro h w hw
    obtain ⟨β, b, e, hne, hA, hb⟩ := h w hw
    refine ⟨β.map lowerT, lowerT b, ?_, by simpa using hne, ?_, ?_⟩
    · rw [liftT_eq_iff.mp e, lowerT_step]
    · rw [← lower_ofList, lift_lower]; exact hA
    · rw [← lower_ofList, lift_lower, liftT_lowerT]; exact hb
  · intro h w hw
    obtain ⟨β, b, rfl, hne, hA, hb⟩ := h w hw
    show lambda A B (liftT [Atom.step β b])
    rw [liftT_step]
    exact ⟨β.map liftT, liftT b, rfl, by simpa using hne, by rw [← lift_ofList]; exact hA,
      by rw [← lift_ofList]; exact hb⟩

/-- [14.2] -/
theorem ofType_arrow {F A B : Value α} :
    F ∷ arrow A B ↔ ∀ w, F w → ∃ β b, w = [Atom.step β b] ∧ β ≠ [] ∧
      lift (ofList β) ⊑ A ∧ B (liftT b) :=
  ofType_lambda

/-- A function of type `(x :: A) -> B x`, given `X`, answers with values of type `B (lift X)`
[14.3]. -/
theorem pi_sound {F A : Value α} {B : Value α → Value α}
    (hB : ∀ S S', S ⊑ S' → B S ⊑ B S') (h : F ∷ lambda A B) (X : Value α) :
    app F X ∷ B (lift X) := by
  intro r hr
  obtain ⟨β, hw, hin⟩ := hr
  obtain ⟨β', b', e, _, _, hb⟩ := ofType_lambda.mp h _ hw
  simp at e
  obtain ⟨rfl, rfl⟩ := e
  rw [liftT_lowerT] at hb
  exact hB _ _ (lift_mono hin) _ hb

/-- A function of type `A -> B` answers with values of type `B`, whatever it is given
[14.4]. -/
theorem arrow_sound {F A B : Value α} (h : F ∷ arrow A B) (X : Value α) : app F X ∷ B :=
  pi_sound (B := fun _ => B) (fun _ _ _ => within_refl _) h X

/-- A lambda has a function type when its domain has the type's domain and its body, on every
finite part of the domain, the type's result [14.5]. -/
theorem lambda_ofType_lambda {D A : Value α} {f B : Value α → Value α} (hD : D ∷ A)
    (hf : ∀ β : List (Tuple α), β ≠ [] → ofList β ⊑ D → f (ofList β) ∷ B (lift (ofList β))) :
    lambda D f ∷ lambda A B := by
  refine ofType_lambda.mpr ?_
  rintro _ ⟨β, b, rfl, hne, hβ, hb⟩
  exact ⟨β, b, rfl, hne, within_trans (lift_mono hβ) hD,
    hf β hne hβ (liftT b) (lift_liftT.mpr hb)⟩

/-- The arrow grows with both of its sides [14.6]. -/
theorem arrow_mono {A B A' B' : Value α} (hA : A ⊑ A') (hB : B ⊑ B') :
    arrow A B ⊑ arrow A' B' :=
  lambda_mono hA fun _ => hB

/-- An arrow from `!` or to `!` holds no function [14.7]. -/
theorem arrow_nothing_left (B : Value α) : arrow nothing B = nothing := by
  ext w; constructor
  · rintro ⟨β, b, rfl, hne, hβ, _⟩
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil β hne
    exact hβ u hu
  · intro h; exact h.elim

/-- [14.7] -/
theorem arrow_nothing_right (A : Value α) : arrow A nothing = nothing := by
  ext w; constructor
  · rintro ⟨β, b, rfl, _, _, hb⟩; exact hb
  · intro h; exact h.elim

/-- Between two arrows, `within` is `within` side by side: `A -> B` is within `A' -> B'`
exactly when `A` is within `A'` and `B` within `B'`, unless a side of the first is `!`. So
`within` between function types needs no look at any function [14.8]. -/
theorem arrow_within_arrow {A B A' B' : Value α} (hA : Inhabited A) (hB : Inhabited B) :
    arrow A B ⊑ arrow A' B' ↔ A ⊑ A' ∧ B ⊑ B' := by
  obtain ⟨u₀, hu₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have step : ∀ u b, A u → B b → arrow A B [Atom.step [u] b] := fun u b hu hb =>
    lambda_step.mpr ⟨by simp, by rw [ofList_singleton]; exact single_within.mpr hu, hb⟩
  constructor
  · intro h
    constructor
    · intro u hu
      exact (lambda_step.mp (h _ (step u b₀ hu hb₀))).2.1 u (by simp [ofList])
    · intro b hb
      exact (lambda_step.mp (h _ (step u₀ b hu₀ hb))).2.2
  · rintro ⟨hA', hB'⟩; exact arrow_mono hA' hB'

/-- The lift of an arrow is the arrow of the lifts [14.9]. -/
theorem lift_arrow (A B : Value α) : lift (arrow A B) = arrow (lift A) (lift B) := by
  unfold arrow; rw [lift_lambda]

/-- Two arrows share the arrow of what their sides share [14.10]. -/
theorem arrow_meet_arrow (A B A' B' : Value α) :
    arrow A B ⊓ arrow A' B' = arrow (A ⊓ A') (B ⊓ B') := by
  ext w; constructor
  · rintro ⟨⟨β, b, rfl, hne, hA, hb⟩, ⟨β', b', e, _, hA', hb'⟩⟩
    simp at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨β, b, rfl, hne, fun u hu => ⟨hA u hu, hA' u hu⟩, hb, hb'⟩
  · rintro ⟨β, b, rfl, hne, hA, hb⟩
    exact ⟨⟨β, b, rfl, hne, fun u hu => (hA u hu).1, hb.1⟩,
      ⟨β, b, rfl, hne, fun u hu => (hA u hu).2, hb.2⟩⟩

/-- Two functions share a function: it takes what both take, and gives what both give. This is
what an evaluator does when a function meets a function type, which is a function too
(`cast` in `Evaluator.lean`) [14.11]. -/
theorem lambda_meet_lambda (A P : Value α) (f g : Value α → Value α) :
    lambda A f ⊓ lambda P g = lambda (A ⊓ P) (fun X => f X ⊓ g X) := by
  ext w; constructor
  · rintro ⟨⟨β, b, rfl, hne, hA, hb⟩, ⟨β', b', e, _, hP, hQ⟩⟩
    simp at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨β, b, rfl, hne, fun u hu => ⟨hA u hu, hP u hu⟩, hb, hQ⟩
  · rintro ⟨β, b, rfl, hne, hAP, hb⟩
    exact ⟨⟨β, b, rfl, hne, fun u hu => (hAP u hu).1, hb.1⟩,
      ⟨β, b, rfl, hne, fun u hu => (hAP u hu).2, hb.2⟩⟩

/-- A function restricted to an arrow: its domain narrowed to the arrow's left side, its results
kept to the arrow's right side [14.12]. -/
theorem lambda_meet_arrow (A P Q : Value α) (f : Value α → Value α) :
    lambda A f ⊓ arrow P Q = lambda (A ⊓ P) (fun X => f X ⊓ Q) :=
  lambda_meet_lambda A P f fun _ => Q

/-! ## No function is data -/

/-- A function shares nothing with `Any` [14.13]. -/
theorem lambda_meet_anything (A : Value α) (f : Value α → Value α) :
    lambda A f ⊓ anything = nothing := by
  ext w; constructor
  · rintro ⟨⟨β, b, rfl, _⟩, hd⟩
    simp [anything, isData, Atom.isData] at hd
  · intro h; exact h.elim

/-- A function given an argument that shares nothing with its domain answers `!` [14.14]. -/
theorem app_lambda_disjoint {A X : Value α} (h : X ⊓ A = nothing) (f : Value α → Value α) :
    app (lambda A f) X = nothing := by
  ext r; constructor
  · rintro ⟨β, hl, hin⟩
    obtain ⟨hne, hA, _⟩ := lambda_step.mp hl
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil β hne
    have hu' : (X ⊓ A) u := ⟨hin u hu, hA u hu⟩
    rw [h] at hu'
    exact hu'
  · intro h; exact h.elim

/-- A function whose parameter is `Any` gets nothing from a function [14.14]. -/
theorem app_data_of_function (f : Value α → Value α) (A : Value α) (g : Value α → Value α) :
    app (lambda anything f) (lambda A g) = nothing :=
  app_lambda_disjoint (lambda_meet_anything A g) f

/-- So a function cannot be given to itself through `Any`:
`((x :: Any) => f x) ((x :: Any) => f x)` is `!` [14.14]. -/
theorem self_application (f : Value α → Value α) :
    app (lambda anything f) (lambda anything f) = nothing :=
  app_data_of_function f anything f

/-- A sum of functions has an arrow type exactly when each of them has it [14.15]. -/
theorem sum_ofType_arrow {F G A B : Value α} :
    F ⊔ G ∷ arrow A B ↔ F ∷ arrow A B ∧ G ∷ arrow A B :=
  ofType_sum

/-- `F :: A -> B` says `dom F :: A` and `cod F :: B`, for a strict function of single steps
[14.16]. -/
theorem arrow_iff_dom_cod {F A B : Value α} (hF : SingleSteps F) (sF : Strict F) :
    F ∷ arrow A B ↔ dom F ∷ A ∧ cod F ∷ B := by
  constructor
  · intro h
    have h' := ofType_arrow.mp h
    constructor
    · refine ofType_iff_within_lower.mpr ?_
      rintro u ⟨β, b, hw, hu⟩
      obtain ⟨β', b', e, _, hA, _⟩ := h' _ hw
      simp at e
      obtain ⟨rfl, rfl⟩ := e
      exact hA _ (lift_liftT.mpr hu)
    · refine ofType_iff_within_lower.mpr ?_
      rintro r ⟨β, hw⟩
      obtain ⟨β', b', e, _, _, hb⟩ := h' _ hw
      simp at e
      obtain ⟨rfl, rfl⟩ := e
      exact hb
  · rintro ⟨hd, hc⟩
    refine ofType_arrow.mpr fun w hw => ?_
    obtain ⟨β, b, rfl⟩ := hF w hw
    refine ⟨β, b, rfl, sF β b hw, ?_, ?_⟩
    · exact within_trans (lift_mono fun u hu => ⟨β, b, hw, hu⟩) hd
    · exact hc _ (lift_liftT.mpr ⟨β, hw⟩)

/-! ## The trivial type of a function -/

/-- Every function has an arrow type: from what it takes to what it gives, each one level up.
For `(x :: Num) => x * x` this is `Num -> Num` [14.17]. -/
theorem ofType_least_arrow {F : Value α} (hF : SingleSteps F) (sF : Strict F) :
    F ∷ arrow (lift (dom F)) (lift (cod F)) :=
  (arrow_iff_dom_cod hF sF).mpr ⟨within_refl _, within_refl _⟩

/-- And that arrow is within every other arrow type of the function: it is the least one [14.17]. -/
theorem least_arrow_within {F A B : Value α} (hF : SingleSteps F) (sF : Strict F)
    (h : F ∷ arrow A B) : arrow (lift (dom F)) (lift (cod F)) ⊑ arrow A B := by
  obtain ⟨hd, hc⟩ := (arrow_iff_dom_cod hF sF).mp h
  exact arrow_mono hd hc

/-- The exact lift of a function forgets nothing: on a lifted argument it gives the lifted
result, at every level. So `lift ((x :: Num) => x * x)` still sends `3@1` to `9@1`; it is
within `Num -> Num`, not equal to it. -/
theorem lift_keeps_dependence (F X : Value α) : app (lift F) (lift X) = lift (app F X) :=
  (lift_app F X).symm

/-- Once a function is an arrow, one more level changes nothing but the level. -/
theorem lift_arrow_is_arrow (A B : Value α) : lift (arrow A B) = arrow (lift A) (lift B) :=
  lift_arrow A B

end Nagelfluh
