import Core.Check

/-!
# Known in, known out

A value is known when every part of it is known exactly: it holds no "something within" and
no "or nothing". A run is a run on known values; a check is a run in which some are not.
This file shows that a run stays one: in an environment that is known, every result is known.
So "something within" and "or nothing" come into a run only through its inputs.

SPEC section 31.
-/

namespace Nagelfluh.Evaluator

open Data

variable {D : Type} [Data D]

/-- What is known is nothing or certainly something [31.1]. -/
theorem known_settled : ∀ {v : Val D}, v.known = true → v.absent ∨ v.present
  | .data d _, _ => Classical.em (d = bot)
  | .alt a b, h => by
    simp only [Val.known, Bool.and_eq_true] at h
    rcases known_settled h.1 with ha | ha
    · rcases known_settled h.2 with hb | hb
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr (Or.inr hb)
    · exact Or.inr (Or.inl ha)
  | .maybe _, h => by simp [Val.known] at h
  | .pair _ _, _ => Or.inr trivial
  | .box _, _ => Or.inr trivial
  | .clo _ _ _, _ => Or.inr trivial
  | .cast _ _, _ => Or.inr trivial
  | .arrow _ _, _ => Or.inr trivial
  | .some _, _ => Or.inr trivial

theorem known_nothing : (Val.nothing : Val D).known = true := rfl

theorem mkPair_known {x y : Val D} (hx : x.known = true) (hy : y.known = true) :
    (mkPair x y).known = true := by
  rcases known_settled hx with ax | px
  · rw [mkPair_none (Or.inl ax)]; rfl
  · rcases known_settled hy with ay | py
    · rw [mkPair_none (Or.inr ay)]; rfl
    · rw [mkPair_some px py]; simp [Val.known, hx, hy]

theorem mkBox_known {x : Val D} (hx : x.known = true) : (mkBox x).known = true := by
  rcases known_settled hx with ax | px
  · rw [mkBox_none ax]; rfl
  · rw [mkBox_some px]; exact hx

theorem fst_known : ∀ {v : Val D}, v.known = true → v.fst.known = true
  | .pair _ _, h => by simp only [Val.known, Bool.and_eq_true] at h; exact h.1
  | .alt _ _, h => by
    simp only [Val.known, Bool.and_eq_true] at h
    simp [Val.fst, Val.known, fst_known h.1, fst_known h.2]
  | .maybe _, h => by simp [Val.known] at h
  | .data _ _, h => h
  | .box _, _ => rfl
  | .clo _ _ _, _ => rfl
  | .cast _ _, _ => rfl
  | .arrow _ _, _ => rfl
  | .some _, _ => rfl

theorem snd_known : ∀ {v : Val D}, v.known = true → v.snd.known = true
  | .pair _ _, h => by simp only [Val.known, Bool.and_eq_true] at h; exact h.2
  | .alt _ _, h => by
    simp only [Val.known, Bool.and_eq_true] at h
    simp [Val.snd, Val.known, snd_known h.1, snd_known h.2]
  | .maybe _, h => by simp [Val.known] at h
  | .data _ _, h => h
  | .box _, _ => rfl
  | .clo _ _ _, _ => rfl
  | .cast _ _, _ => rfl
  | .arrow _ _, _ => rfl
  | .some _, _ => rfl

theorem unbox_known : ∀ {v : Val D}, v.known = true → v.unbox.known = true
  | .box _, h => h
  | .alt _ _, h => by
    simp only [Val.known, Bool.and_eq_true] at h
    simp [Val.unbox, Val.known, unbox_known h.1, unbox_known h.2]
  | .maybe _, h => by simp [Val.known] at h
  | .data _ _, h => h
  | .pair _ _, _ => rfl
  | .clo _ _ _, _ => rfl
  | .cast _ _, _ => rfl
  | .arrow _ _, _ => rfl
  | .some _, _ => rfl

theorem lookup_known : ∀ {ρ : Val D} (i : Nat), ρ.known = true → (lookup ρ i).known = true
  | .pair _ _, 0, h => by simp only [Val.known, Bool.and_eq_true] at h; exact h.1
  | .pair _ ρ, i + 1, h => by
    simp only [Val.known, Bool.and_eq_true] at h
    exact lookup_known (ρ := ρ) i h.2
  | .maybe _, _, h => by simp [Val.known] at h
  | .data _ _, _, _ => rfl
  | .box _, _, _ => rfl
  | .alt _ _, _, _ => rfl
  | .clo _ _ _, _, _ => rfl
  | .cast _ _, _, _ => rfl
  | .arrow _ _, _, _ => rfl
  | .some _, _, _ => rfl

theorem fitData_is_known {t : Val D} (ht : t.known = true) (d : D) :
    (fitData t d true).known = true := by
  rw [fitData_known (by simp [known_dknown ht])]; rfl

theorem narrow_known {G : Val D} (hG : G.known = true) :
    ∀ {t : Val D}, t.known = true → (narrow G t).known = true
  | .data d k, h => by
    have hk : k = true := h
    subst hk
    exact fitData_is_known hG d
  | .alt _ _, h => by
    simp only [Val.known, Bool.and_eq_true] at h
    simp [narrow, Val.known, narrow_known hG h.1, narrow_known hG h.2]
  | .maybe _, h => by simp [Val.known] at h
  | .pair _ _, h => h
  | .box _, h => h
  | .clo _ _ _, h => h
  | .cast _ _, h => h
  | .arrow _ _, h => h
  | .some _, h => h

/-- What a known function takes is known [31.1]. -/
theorem dom_known : ∀ {f : Val D}, f.known = true → f.dom.known = true
  | .clo _ _ _, h => by simp only [Val.known, Bool.and_eq_true] at h; exact h.1
  | .cast _ _, h => by
    simp only [Val.known, Bool.and_eq_true] at h
    exact narrow_known (dom_known h.1) (dom_known h.2)
  | .arrow _ _, h => by simp only [Val.known, Bool.and_eq_true] at h; exact h.1
  | .some _, h => by simp [Val.known] at h
  | .alt _ _, h => by
    simp only [Val.known, Bool.and_eq_true] at h
    simp [Val.dom, Val.known, dom_known h.1, dom_known h.2]
  | .maybe _, h => by simp [Val.known] at h
  | .data _ _, _ => rfl
  | .pair _ _, _ => rfl
  | .box _, _ => rfl

theorem mkCast_known {g t : Val D} (hg : g.known = true) (ht : t.known = true) :
    (mkCast g t).known = true := by
  have hc : (Val.cast g t).known = true := by simp [Val.known, hg, ht]
  rcases known_settled (dom_known hc) with h | h
  · rw [mkCast_none h]; rfl
  · rw [mkCast_some h]; exact hc

theorem fitFn_known {g : Val D} (hg : g.known = true) :
    ∀ {t : Val D}, t.known = true → (fitFn g t).known = true
  | .clo _ _ _, h => mkCast_known hg h
  | .cast _ _, h => mkCast_known hg h
  | .arrow _ _, h => mkCast_known hg h
  | .some _, h => mkCast_known hg h
  | .alt _ _, h => by
    simp only [Val.known, Bool.and_eq_true] at h
    simp [fitFn, Val.known, fitFn_known hg h.1, fitFn_known hg h.2]
  | .maybe _, h => by simp [Val.known] at h
  | .data _ _, _ => rfl
  | .pair _ _, _ => rfl
  | .box _, _ => rfl

theorem fitPair_known {fa fb : Val D → Val D} (ha : ∀ s, s.known = true → (fa s).known = true)
    (hb : ∀ s, s.known = true → (fb s).known = true) :
    ∀ {t : Val D}, t.known = true → (fitPair t fa fb).known = true
  | .pair _ _, h => by
    simp only [Val.known, Bool.and_eq_true] at h
    exact mkPair_known (ha _ h.1) (hb _ h.2)
  | .alt _ _, h => by
    simp only [Val.known, Bool.and_eq_true] at h
    simp [fitPair, Val.known, fitPair_known ha hb h.1, fitPair_known ha hb h.2]
  | .maybe _, h => by simp [Val.known] at h
  | .data _ _, _ => rfl
  | .box _, _ => rfl
  | .clo _ _ _, _ => rfl
  | .cast _ _, _ => rfl
  | .arrow _ _, _ => rfl
  | .some _, _ => rfl

theorem fitBox_known {fa : Val D → Val D} (ha : ∀ s, s.known = true → (fa s).known = true) :
    ∀ {t : Val D}, t.known = true → (fitBox t fa).known = true
  | .box _, h => mkBox_known (ha _ h)
  | .alt _ _, h => by
    simp only [Val.known, Bool.and_eq_true] at h
    simp [fitBox, Val.known, fitBox_known ha h.1, fitBox_known ha h.2]
  | .maybe _, h => by simp [Val.known] at h
  | .data _ _, _ => rfl
  | .pair _ _, _ => rfl
  | .clo _ _ _, _ => rfl
  | .cast _ _, _ => rfl
  | .arrow _ _, _ => rfl
  | .some _, _ => rfl

/-- What is known, fitted at a known type, is known [31.1]. -/
theorem fit_known : ∀ {v : Val D}, v.known = true → ∀ {t : Val D}, t.known = true →
    (fit t v).known = true
  | .data d k, h, t, ht => by
    have hk : k = true := h
    subst hk
    exact fitData_is_known ht d
  | .pair _ _, h, t, ht => by
    simp only [Val.known, Bool.and_eq_true] at h
    exact fitPair_known (fun _ hs => fit_known h.1 hs) (fun _ hs => fit_known h.2 hs) ht
  | .box a, h, t, ht => fitBox_known (fun _ hs => fit_known (v := a) h hs) ht
  | .alt _ _, h, _, ht => by
    simp only [Val.known, Bool.and_eq_true] at h
    simp [fit, Val.known, fit_known h.1 ht, fit_known h.2 ht]
  | .maybe _, h, _, _ => by simp [Val.known] at h
  | .clo d e ρ, h, t, ht => fitFn_known (g := .clo d e ρ) h ht
  | .cast g u, h, t, ht => fitFn_known (g := .cast g u) h ht
  | .arrow a b, h, t, ht => fitFn_known (g := .arrow a b) h ht
  | .some u, h, t, ht => fitFn_known (g := .some u) h ht

theorem primV_is_known (o : Op D) {x y : Val D} (hx : x.known = true) (hy : y.known = true) :
    (primV o x y).known = true := by
  rw [primV_known (by simp [known_dknown hx, known_dknown hy])]; rfl

theorem foldV_is_known {av : Val D} {r s : D → Val D} (ha : av.known = true)
    (hr : ∀ x, (r x).known = true) : (foldV av r s).known = true := by
  rw [foldV_known (by
    simp [known_dknown ha, (allKnown_iff r).mpr fun x => known_dknown (hr x)])]
  rfl

mutual
  /-- In a known environment the result is known [31.2]. -/
  theorem Eval.known {e : Term D} {ρ r : Val D} (h : Eval e ρ r) (hρ : ρ.known = true) :
      r.known = true :=
    match e, ρ, r, h with
    | _, _, _, .var i ρ => lookup_known i hρ
    | _, _, _, .const _ _ => rfl
    | _, _, _, .pair h₁ h₂ => mkPair_known (Eval.known h₁ hρ) (Eval.known h₂ hρ)
    | _, _, _, .fst h₁ => fst_known (Eval.known h₁ hρ)
    | _, _, _, .snd h₁ => snd_known (Eval.known h₁ hρ)
    | _, _, _, .box h₁ => mkBox_known (Eval.known h₁ hρ)
    | _, _, _, .unbox h₁ => unbox_known (Eval.known h₁ hρ)
    | _, _, _, .prim (o := o) h₁ h₂ => primV_is_known o (Eval.known h₁ hρ) (Eval.known h₂ hρ)
    | _, _, _, .sum h₁ h₂ => by
      simp [Val.known, Eval.known h₁ hρ, Eval.known h₂ hρ]
    | _, _, _, .ascribe h₁ h₂ => fit_known (Eval.known h₁ hρ) (Eval.known h₂ hρ)
    | _, _, _, .define h₁ h₂ =>
      Eval.known h₂ (by simp [Val.known, Eval.known h₁ hρ, hρ])
    | _, _, _, .lam h₁ => by simp [Val.known, Eval.known h₁ hρ, hρ]
    | _, _, _, .arrow h₁ h₂ => by simp [Val.known, Eval.known h₁ hρ, Eval.known h₂ hρ]
    | _, _, _, .app h₁ h₂ h₃ => Apply.known h₃ (Eval.known h₁ hρ) (Eval.known h₂ hρ)
    | _, _, _, .fold h₁ h₂ h₃ _ =>
      foldV_is_known (Eval.known h₂ hρ) fun x => Apply.known (h₃ x) (Eval.known h₁ hρ) rfl
    | _, _, _, .moved h₁ => by rw [known_shiftV]; exact Eval.known h₁ hρ
  termination_by structural h
  theorem Apply.known {f a r : Val D} (h : Apply f a r) (hf : f.known = true)
      (ha : a.known = true) : r.known = true :=
    match f, a, r, h, hf with
    | _, _, _, .fn _ hrun, hf => Run.known hrun hf (fit_known ha (dom_known hf))
    | _, _, _, .alt h₁ h₂, hf => by
      simp only [Val.known, Bool.and_eq_true] at hf
      simp [Val.known, Apply.known h₁ hf.1 ha, Apply.known h₂ hf.2 ha]
    | _, _, _, .maybe _, hf => by simp [Val.known] at hf
    | _, _, _, .data, hf => hf
    | _, _, _, .pair, _ => rfl
    | _, _, _, .box, _ => rfl
  termination_by structural h
  theorem Run.known {f p r : Val D} (h : Run f p r) (hf : f.known = true)
      (hp : p.known = true) : r.known = true :=
    match f, p, r, h, hf with
    | _, _, _, .clo_none _, _ => rfl
    | _, _, _, .clo _ hbody, hf => by
      simp only [Val.known, Bool.and_eq_true] at hf
      exact Eval.known hbody (by simp [Val.known, hp, hf.2])
    | _, _, _, .clo_maybe hn hnp _, _ =>
      ((known_settled hp).elim (fun h => hn h) (fun h => hnp h)).elim
    | _, _, _, .arrow_none _, _ => rfl
    | _, _, _, .arrow _, hf => by simp only [Val.known, Bool.and_eq_true] at hf; exact hf.2
    | _, _, _, .arrow_maybe hn hnp, _ =>
      ((known_settled hp).elim (fun h => hn h) (fun h => hnp h)).elim
    | _, _, _, .cast h₁ h₂, hf => by
      simp only [Val.known, Bool.and_eq_true] at hf
      exact fit_known (Apply.known h₁ hf.1 hp) (Res.known h₂ hf.2 hp)
    | _, _, _, .some_none _, _ => rfl
    | _, _, _, .some _ _, hf => by simp [Val.known] at hf
    | _, _, _, .other _, _ => rfl
  termination_by structural h
  theorem Res.known {t p s : Val D} (h : Res t p s) (ht : t.known = true)
      (hp : p.known = true) : s.known = true :=
    match t, p, s, h, ht with
    | _, _, _, .arrow, ht => by simp only [Val.known, Bool.and_eq_true] at ht; exact ht.2
    | _, _, _, .other _ hrun, ht => Run.known hrun ht hp
  termination_by structural h
end

end Nagelfluh.Evaluator
