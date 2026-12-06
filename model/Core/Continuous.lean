import Core.Linear

/-!
# Continuity

A former `f` is continuous when a tuple is in `f X` exactly when it is in `f B` for some finite
part `B` of `X`: a result never needs infinitely much of the argument. Continuous formers are
monotone, and applying a function to an argument is running its body on the argument
(`app_lambda`) only because bodies are continuous.

Every former of the language is continuous; the lemmas here are the building blocks of that
proof (`Term.cont`).

SPEC section 11.
-/

namespace Nagelfluh

universe u
variable {α : Type u}

/-- `f` is continuous [11.1]. -/
def Cont (f : Value α → Value α) : Prop :=
  ∀ X w, f X w ↔ ∃ β : List (Tuple α), ofList β ⊑ X ∧ f (ofList β) w

/-- Continuous formers are monotone: bigger in, bigger out [11.2]. -/
theorem Cont.mono {f : Value α → Value α} (hf : Cont f) {X Y : Value α} (h : X ⊑ Y) :
    f X ⊑ f Y := by
  intro w hw
  obtain ⟨β, hβ, hfw⟩ := (hf X w).mp hw
  exact (hf Y w).mpr ⟨β, within_trans hβ h, hfw⟩

/-- Finitely many tuples of `g X` need only a finite part of `X`. -/
theorem Cont.finite_all {g : Value α → Value α} (hg : Cont g) (X : Value α) :
    ∀ γ : List (Tuple α), ofList γ ⊑ g X → ∃ β, ofList β ⊑ X ∧ ofList γ ⊑ g (ofList β)
  | [], _ => ⟨[], ofList_nil_within X, ofList_nil_within _⟩
  | u :: γ, h => by
    obtain ⟨β₁, h₁, hu⟩ := (hg X u).mp (h u (by simp [ofList]))
    obtain ⟨β₂, h₂, hγ⟩ := hg.finite_all X γ (fun v hv => h v (List.mem_cons_of_mem u hv))
    refine ⟨β₁ ++ β₂, ofList_append_within h₁ h₂, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hg.mono (ofList_append_left β₁ β₂) _ hu
    · exact hg.mono (ofList_append_right β₁ β₂) _ (hγ v hv)

/-- [11.3] -/
theorem Cont_id : Cont (fun X : Value α => X) := by
  intro X w; constructor
  · intro hw; exact ⟨[w], by rw [ofList_singleton]; exact single_within.mpr hw, by simp [ofList]⟩
  · rintro ⟨β, hβ, hw⟩; exact hβ w hw

/-- [11.3] -/
theorem Cont_const (c : Value α) : Cont (fun _ : Value α => c) := by
  intro X w; constructor
  · intro hw; exact ⟨[], ofList_nil_within X, hw⟩
  · rintro ⟨_, _, hw⟩; exact hw

/-- [11.3] -/
theorem Cont_sum {f g : Value α → Value α} (hf : Cont f) (hg : Cont g) :
    Cont (fun X => f X ⊔ g X) := by
  intro X w; constructor
  · rintro (h | h)
    · obtain ⟨β, hβ, hw⟩ := (hf X w).mp h; exact ⟨β, hβ, Or.inl hw⟩
    · obtain ⟨β, hβ, hw⟩ := (hg X w).mp h; exact ⟨β, hβ, Or.inr hw⟩
  · rintro ⟨β, hβ, h | h⟩
    · exact Or.inl (hf.mono hβ w h)
    · exact Or.inr (hg.mono hβ w h)

/-- [11.3] -/
theorem Cont_meet {f g : Value α → Value α} (hf : Cont f) (hg : Cont g) :
    Cont (fun X => f X ⊓ g X) := by
  intro X w; constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨β₁, hβ₁, hw₁⟩ := (hf X w).mp h₁
    obtain ⟨β₂, hβ₂, hw₂⟩ := (hg X w).mp h₂
    exact ⟨β₁ ++ β₂, ofList_append_within hβ₁ hβ₂,
      hf.mono (ofList_append_left β₁ β₂) w hw₁, hg.mono (ofList_append_right β₁ β₂) w hw₂⟩
  · rintro ⟨β, hβ, h₁, h₂⟩
    exact ⟨hf.mono hβ w h₁, hg.mono hβ w h₂⟩

/-- [11.3] -/
theorem Cont_tuple {f g : Value α → Value α} (hf : Cont f) (hg : Cont g) :
    Cont (fun X => f X ⋅ g X) := by
  intro X w; constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    obtain ⟨β₁, hβ₁, hfu⟩ := (hf X u).mp hu
    obtain ⟨β₂, hβ₂, hgv⟩ := (hg X v).mp hv
    exact ⟨β₁ ++ β₂, ofList_append_within hβ₁ hβ₂, u, v,
      hf.mono (ofList_append_left β₁ β₂) u hfu, hg.mono (ofList_append_right β₁ β₂) v hgv, rfl⟩
  · rintro ⟨β, hβ, u, v, hfu, hgv, rfl⟩
    exact ⟨u, v, hf.mono hβ u hfu, hg.mono hβ v hgv, rfl⟩

/-- A linear former after a continuous one is continuous [11.3]. -/
theorem Linear.cont (L : Linear α) {f : Value α → Value α} (hf : Cont f) :
    Cont (fun X => L.run (f X)) := by
  intro X w; constructor
  · rintro ⟨u, hu, hw⟩
    obtain ⟨β, hβ, hfu⟩ := (hf X u).mp hu
    exact ⟨β, hβ, u, hfu, hw⟩
  · rintro ⟨β, hβ, u, hfu, hw⟩
    exact ⟨u, hf.mono hβ u hfu, hw⟩

theorem Cont_box (l : Option α) {f : Value α → Value α} (hf : Cont f) :
    Cont (fun X => box l (f X)) :=
  (Linear.boxing l).cont hf

theorem Cont_unbox (l : Option α) {f : Value α → Value α} (hf : Cont f) :
    Cont (fun X => unbox l (f X)) := by
  have h := (Linear.unboxing l).cont hf
  simpa only [Linear.run_unboxing] using h

/-- A former continuous in each of two arguments, the second fed by a continuous former [11.3]. -/
theorem Cont_comp {F : Value α → Value α → Value α} {g : Value α → Value α}
    (hF₁ : ∀ Y, Cont (fun X => F X Y)) (hF₂ : ∀ X, Cont (fun Y => F X Y)) (hg : Cont g) :
    Cont (fun X => F X (g X)) := by
  intro X w; constructor
  · intro hw
    obtain ⟨γ, hγ, hFγ⟩ := (hF₂ X (g X) w).mp hw
    obtain ⟨β₁, h₁, hgγ⟩ := hg.finite_all X γ hγ
    obtain ⟨β₂, h₂, hFβ⟩ := (hF₁ (ofList γ) X w).mp hFγ
    refine ⟨β₁ ++ β₂, ofList_append_within h₁ h₂, ?_⟩
    have h : F (ofList (β₁ ++ β₂)) (ofList γ) w :=
      (hF₁ (ofList γ)).mono (ofList_append_right β₁ β₂) w hFβ
    exact (hF₂ _).mono (within_trans hgγ (hg.mono (ofList_append_left β₁ β₂))) w h
  · rintro ⟨β, hβ, hw⟩
    exact (hF₂ X).mono (hg.mono hβ) w ((hF₁ _).mono hβ w hw)

end Nagelfluh
