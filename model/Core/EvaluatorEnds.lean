import Core.EvaluatorLevel

/-!
# Every run ends, with one result

For the evaluator of `Evaluator.lean`: every term, in every environment, has a result
(`terminates`), and only one (`one_result`).

What makes every run end is how a function meets a type: a function `g` meets a function type
`t` as `g` restricted to it, `cast g t`, and is never passed on whole. Restricted, `g` takes
only what fits the domain of `t`, and its result is fitted to the type `t` gives.

`Good v P`: `v` is a good value, and used as a type its members are the values in `P`. The
members of every type hold all data, and with two members their alternatives, and with a member
that member or nothing (`Cl`). Beyond that:

- a pair type has the pairs of members of its sides, a box type the boxes of members;
- alternatives of types have the members of each;
- a function type `f` has the functions restricted to it, `cast g f`, that have a result on
  every member of the domain of `f`, the result fitted to the result type being a member of
  that type. A function is good when its domain is, it gives a result type for every member of
  the domain, and those are good.

Then:

1. `refit`: a member of one good type, fitted at another, is a member of that one.
2. `members_good`: a member of a good type is a good value.
3. `good_fits`: a good value fitted at a good type is a member of it.
4. `good_shift`: a good value moved to another level is good.
5. `eval_total`: in a good environment every term has a result, and its results are good.
6. `all_good`: every value is good.
7. `terminates`: so every term has a result in every environment.
8. `one_result`: and only one.

SPEC section 27.
-/

namespace Nagelfluh.Evaluator

open Data

variable {D : Type} [Data D]

/-! ## Members -/

/-- All data, the values in `C`, and from these their alternatives and "or nothing". -/
inductive Cl (C : Val D → Prop) : Val D → Prop
  | data (d : D) (k : Bool) : Cl C (.data d k)
  | base {v : Val D} : C v → Cl C v
  | alt {a b : Val D} : Cl C a → Cl C b → Cl C (.alt a b)
  | maybe {a : Val D} : Cl C a → Cl C (.maybe a)

theorem Cl.opt {C : Val D → Prop} {v : Val D} (h : Cl C v) : Cl C (opt v) := by
  cases v with
  | data d k => exact Cl.maybe h
  | maybe a => exact h
  | pair a b => exact Cl.maybe h
  | box a => exact Cl.maybe h
  | alt a b => exact Cl.maybe h
  | clo d e ρ => exact Cl.maybe h
  | cast g t => exact Cl.maybe h
  | arrow a b => exact Cl.maybe h
  | some t => exact Cl.maybe h

theorem Cl.mono {C C' : Val D → Prop} (hC : ∀ v, C v → C' v) {v : Val D} (h : Cl C v) :
    Cl C' v := by
  induction h with
  | data d k => exact Cl.data d k
  | base hc => exact Cl.base (hC _ hc)
  | alt _ _ iha ihb => exact Cl.alt iha ihb
  | maybe _ ih => exact Cl.maybe ih

/-- To show something of everything in `Cl C`: show it of data, of what is in `C`, and that it
passes to alternatives and to "or nothing". -/
theorem Cl.all {C X : Val D → Prop} (hdata : ∀ d k, X (.data d k))
    (halt : ∀ a b, X a → X b → X (.alt a b)) (hmaybe : ∀ a, X a → X (.maybe a))
    (hbase : ∀ b, C b → X b) : ∀ b, Cl C b → X b := by
  intro b hb
  induction hb with
  | data d k => exact hdata d k
  | base hc => exact hbase _ hc
  | alt _ _ iha ihb => exact halt _ _ iha ihb
  | maybe _ ih => exact hmaybe _ ih

/-- `Good v P`: `v` is a good value, and used as a type its members are the values in `P`. -/
inductive Good : Val D → (Val D → Prop) → Prop
  | data (d : D) (k : Bool) : Good (.data d k) (Cl fun _ => False)
  | pair {σ ρ : Val D} {P Q : Val D → Prop} : Good σ P → Good ρ Q →
      Good (.pair σ ρ) (Cl fun w => ∃ a b, w = .pair a b ∧ P a ∧ Q b)
  | box {σ : Val D} {P : Val D → Prop} : Good σ P →
      Good (.box σ) (Cl fun w => ∃ a, w = .box a ∧ P a)
  | alt {σ ρ : Val D} {P Q : Val D → Prop} : Good σ P → Good ρ Q →
      Good (.alt σ ρ) (Cl fun w => P w ∨ Q w)
  | maybe {σ : Val D} {P : Val D → Prop} : Good σ P → Good (.maybe σ) (Cl P)
  /-- A function: its domain is good with members `PA`; for each of them it gives a result
  type; each result type `s` is good with members `PB p s`. Its members are the functions
  restricted to it that have a result on every member of the domain, which fitted to `s` is a
  member of `s`. -/
  | fn {f : Val D} {PA : Val D → Prop} {PB : Val D → Val D → Val D → Prop} :
      f.isFun = true → Good f.dom PA → (∀ p, PA p → ∃ s, Res f p s) →
      (∀ p s, PA p → Res f p s → Good s (PB p s)) →
      Good f (Cl fun w => ∃ g, w = .cast g f ∧
        ∀ b, PA b → (∃ r, Apply g b r) ∧ ∀ r s, Apply g b r → Res f b s → PB b s (fit s r))

theorem Good.congr {v : Val D} {P P' : Val D → Prop} (h : Good v P) (e : ∀ w, P w ↔ P' w) :
    Good v P' := by
  have : P = P' := funext fun w => propext (e w)
  rw [← this]; exact h

/-- `v` is a good value. -/
def IsGood (v : Val D) : Prop := ∃ P, Good v P

/-- All data is a member of every type. -/
theorem members_data {t : Val D} {P : Val D → Prop} (h : Good t P) (d : D) (k : Bool) :
    P (.data d k) := by
  cases h <;> exact Cl.data d k

theorem members_alt {t : Val D} {P : Val D → Prop} (h : Good t P) {a b : Val D} (ha : P a)
    (hb : P b) : P (.alt a b) := by
  cases h <;> exact Cl.alt ha hb

theorem members_opt {t : Val D} {P : Val D → Prop} (h : Good t P) {a : Val D} (ha : P a) :
    P (opt a) := by
  cases h <;> exact Cl.opt ha

/-- Data fitted at any type is a member of every type. -/
theorem members_fitData {t : Val D} {P : Val D → Prop} (h : Good t P) (σ : Val D) (d : D)
    (k : Bool) : P (fitData σ d k) :=
  fitData_cases σ d k P (fun _ _ => members_data h _ _)
    (fun _ => members_opt h (members_data h _ false))

/-- The parts of a good function. -/
theorem good_fn_inv {w : Val D} {Qw : Val D → Prop} (h : Good w Qw) (hf : w.isFun = true) :
    ∃ (QA : Val D → Prop) (QB : Val D → Val D → Val D → Prop),
      Good w.dom QA ∧ (∀ p, QA p → ∃ s, Res w p s) ∧
      (∀ p s, QA p → Res w p s → Good s (QB p s)) ∧
      Qw = Cl fun x => ∃ g, x = .cast g w ∧
        ∀ b, QA b → (∃ r, Apply g b r) ∧ ∀ r s, Apply g b r → Res w b s → QB b s (fit s r) := by
  cases h with
  | fn _ hdom tot ty => exact ⟨_, _, hdom, tot, ty, rfl⟩
  | data d k => simp [Val.isFun] at hf
  | pair _ _ => simp [Val.isFun] at hf
  | box _ => simp [Val.isFun] at hf
  | alt _ _ => simp [Val.isFun] at hf
  | maybe _ => simp [Val.isFun] at hf

/-! ## Fitting at a function, and fitting a function -/

theorem fitPair_fun {f : Val D} (hf : f.isFun = true) (fa fb : Val D → Val D) :
    fitPair f fa fb = .nothing := by
  cases f <;> first | rfl | simp [Val.isFun] at hf

theorem fitBox_fun {f : Val D} (hf : f.isFun = true) (fa : Val D → Val D) :
    fitBox f fa = .nothing := by
  cases f <;> first | rfl | simp [Val.isFun] at hf

theorem fitFn_fun {f : Val D} (hf : f.isFun = true) (g : Val D) : fitFn g f = mkCast g f := by
  cases f <;> first | rfl | simp [Val.isFun] at hf

theorem fit_fun {f : Val D} (hf : f.isFun = true) (t : Val D) : fit t f = fitFn f t := by
  cases f <;> first | rfl | simp [Val.isFun] at hf

/-- A strict pair is among the members when the pair is: nothing is data, and "or nothing"
keeps a member. -/
theorem mkPair_cl {C : Val D → Prop} {x y : Val D} (h : C (.pair x y)) : Cl C (mkPair x y) :=
  mkPair_cases x y (Cl C) (Cl.data _ _) (Cl.base h) (Cl.maybe (Cl.base h))

theorem mkBox_cl {C : Val D → Prop} {x : Val D} (h : C (.box x)) : Cl C (mkBox x) :=
  mkBox_cases x (Cl C) (Cl.data _ _) (Cl.base h) (Cl.maybe (Cl.base h))

/-- A pair fitted at a good type is a member of it, when its sides fitted are. -/
theorem fitPair_mem {τ : Val D} {Q : Val D → Prop} (hτ : Good τ Q) {fa fb : Val D → Val D}
    (ha : ∀ {τ₁ : Val D} {Q₁ : Val D → Prop}, Good τ₁ Q₁ → Q₁ (fa τ₁))
    (hb : ∀ {τ₁ : Val D} {Q₁ : Val D → Prop}, Good τ₁ Q₁ → Q₁ (fb τ₁)) :
    Q (fitPair τ fa fb) := by
  induction hτ with
  | data d k => exact Cl.data _ _
  | pair h₁ h₂ => exact mkPair_cl ⟨_, _, rfl, ha h₁, hb h₂⟩
  | box h₁ => exact Cl.data _ _
  | alt h₁ h₂ ih₁ ih₂ => exact Cl.alt (Cl.base (Or.inl ih₁)) (Cl.base (Or.inr ih₂))
  | maybe h₁ ih => exact Cl.opt (Cl.base ih)
  | fn hf _ _ _ _ _ => rw [fitPair_fun hf]; exact Cl.data _ _

theorem fitBox_mem {τ : Val D} {Q : Val D → Prop} (hτ : Good τ Q) {fa : Val D → Val D}
    (ha : ∀ {τ₁ : Val D} {Q₁ : Val D → Prop}, Good τ₁ Q₁ → Q₁ (fa τ₁)) :
    Q (fitBox τ fa) := by
  induction hτ with
  | data d k => exact Cl.data _ _
  | pair h₁ h₂ => exact Cl.data _ _
  | box h₁ => exact mkBox_cl ⟨_, rfl, ha h₁⟩
  | alt h₁ h₂ ih₁ ih₂ => exact Cl.alt (Cl.base (Or.inl ih₁)) (Cl.base (Or.inr ih₂))
  | maybe h₁ ih => exact Cl.opt (Cl.base ih)
  | fn hf _ _ _ _ _ => rw [fitBox_fun hf]; exact Cl.data _ _

/-- A function fitted at a good type is a member of it, when restricted to any good function
type it is a member of that. -/
theorem fitFn_mem {τ : Val D} {Q : Val D → Prop} (hτ : Good τ Q) (g : Val D)
    (hg : ∀ {w : Val D} {Qw : Val D → Prop}, Good w Qw → w.isFun = true → Qw (.cast g w)) :
    Q (fitFn g τ) := by
  induction hτ with
  | data d k => exact Cl.data _ _
  | pair h₁ h₂ => exact Cl.data _ _
  | box h₁ => exact Cl.data _ _
  | alt h₁ h₂ ih₁ ih₂ => exact Cl.alt (Cl.base (Or.inl ih₁)) (Cl.base (Or.inr ih₂))
  | maybe h₁ ih => exact Cl.opt (Cl.base ih)
  | fn hf hdom tot ty _ _ =>
    rw [fitFn_fun hf]
    have hm := hg (Good.fn hf hdom tot ty) hf
    exact mkCast_cases g _ _ (Cl.data _ _) hm (Cl.maybe hm)

/-- To show every `Cl C` fitted at `τ` a member: show it of what is in `C`. -/
theorem fit_cl {τ : Val D} {Q : Val D → Prop} (hτ : Good τ Q) {C : Val D → Prop}
    (hC : ∀ b, C b → Q (fit τ b)) : ∀ b, Cl C b → Q (fit τ b) :=
  Cl.all (X := fun b => Q (fit τ b)) (fun _ _ => members_fitData hτ _ _ _)
    (fun _ _ ha hb => members_alt hτ ha hb) (fun _ ha => members_opt hτ ha) hC

/-- To show something of every member of a good type: show it of data, of pairs and boxes of
members, of member functions, and that it passes to alternatives and to "or nothing". -/
theorem members_cases {τ : Val D} {Q : Val D → Prop} (hτ : Good τ Q) {X : Val D → Prop}
    (hdata : ∀ d k, X (.data d k)) (halt : ∀ a b, X a → X b → X (.alt a b))
    (hmaybe : ∀ a, X a → X (.maybe a))
    (hpair : ∀ {τ₁ τ₂ : Val D} {Q₁ Q₂ : Val D → Prop}, Good τ₁ Q₁ → Good τ₂ Q₂ →
      ∀ x y, Q₁ x → Q₂ y → X (.pair x y))
    (hbox : ∀ {τ₁ : Val D} {Q₁ : Val D → Prop}, Good τ₁ Q₁ → ∀ x, Q₁ x → X (.box x))
    (hfn : ∀ {w : Val D} {PA : Val D → Prop} {PB : Val D → Val D → Val D → Prop},
      w.isFun = true → Good w.dom PA → (∀ p, PA p → ∃ s, Res w p s) →
      (∀ p s, PA p → Res w p s → Good s (PB p s)) → ∀ g,
      (∀ b, PA b → (∃ r, Apply g b r) ∧ ∀ r s, Apply g b r → Res w b s → PB b s (fit s r)) →
      X (.cast g w)) :
    ∀ b, Q b → X b := by
  induction hτ with
  | data d k => exact Cl.all hdata halt hmaybe (fun _ h => h.elim)
  | pair h₁ h₂ =>
    refine Cl.all hdata halt hmaybe ?_
    rintro _ ⟨x, y, rfl, hx, hy⟩
    exact hpair h₁ h₂ x y hx hy
  | box h₁ =>
    refine Cl.all hdata halt hmaybe ?_
    rintro _ ⟨x, rfl, hx⟩
    exact hbox h₁ x hx
  | alt h₁ h₂ ih₁ ih₂ =>
    exact Cl.all hdata halt hmaybe (fun b hb => hb.elim (ih₁ b) (ih₂ b))
  | maybe h₁ ih => exact Cl.all hdata halt hmaybe ih
  | fn hf hdom tot ty _ _ =>
    refine Cl.all hdata halt hmaybe ?_
    rintro _ ⟨g, rfl, hg⟩
    exact hfn hf hdom tot ty g hg

/-- `members_cases` for "fitted at `σ'` it is a member of `σ`". -/
theorem back {σ : Val D} {P : Val D → Prop} (hσ : Good σ P) (σ' : Val D) {τ : Val D}
    {Q : Val D → Prop} (hτ : Good τ Q)
    (hpair : ∀ {τ₁ τ₂ : Val D} {Q₁ Q₂ : Val D → Prop}, Good τ₁ Q₁ → Good τ₂ Q₂ →
      ∀ x y, Q₁ x → Q₂ y → P (fit σ' (.pair x y)))
    (hbox : ∀ {τ₁ : Val D} {Q₁ : Val D → Prop}, Good τ₁ Q₁ → ∀ x, Q₁ x → P (fit σ' (.box x)))
    (hfn : ∀ {w : Val D} {PA : Val D → Prop} {PB : Val D → Val D → Val D → Prop},
      w.isFun = true → Good w.dom PA → (∀ p, PA p → ∃ s, Res w p s) →
      (∀ p s, PA p → Res w p s → Good s (PB p s)) → ∀ g,
      (∀ b, PA b → (∃ r, Apply g b r) ∧ ∀ r s, Apply g b r → Res w b s → PB b s (fit s r)) →
      P (fit σ' (.cast g w))) :
    ∀ b, Q b → P (fit σ' b) :=
  members_cases hτ (X := fun b => P (fit σ' b)) (fun _ _ => members_fitData hσ _ _ _)
    (fun _ _ ha hb => members_alt hσ ha hb) (fun _ ha => members_opt hσ ha) hpair hbox hfn

/-! ## Narrowed types -/

theorem opt_forms (v : Val D) : (∃ a, v = .maybe a ∧ opt v = v) ∨ opt v = .maybe v := by
  cases v <;> first | exact Or.inr rfl | exact Or.inl ⟨_, rfl, rfl⟩

theorem narrow_fun {f : Val D} (hf : f.isFun = true) (G : Val D) : narrow G f = f := by
  cases f <;> first | rfl | simp [Val.isFun] at hf

theorem cl_cl {C : Val D → Prop} (w : Val D) : Cl (Cl C) w ↔ Cl C w :=
  ⟨Cl.all (fun d k => Cl.data d k) (fun _ _ => Cl.alt) (fun _ => Cl.maybe) (fun _ h => h) w,
    Cl.base⟩

theorem members_maybe {t : Val D} {P : Val D → Prop} (h : Good t P) {a : Val D} (ha : P a) :
    P (.maybe a) := by
  cases h <;> exact Cl.maybe ha

/-- The members of a good type are closed under data, alternatives and "or nothing". -/
theorem good_closed {t : Val D} {P : Val D → Prop} (h : Good t P) (w : Val D) : Cl P w ↔ P w :=
  ⟨Cl.all (fun _ _ => members_data h _ _) (fun _ _ => members_alt h)
    (fun _ => members_maybe h) (fun _ h => h) w, Cl.base⟩

/-- A good type narrowed is a good type with the same members. -/
theorem good_narrow {t : Val D} {P : Val D → Prop} (h : Good t P) (G : Val D) :
    Good (narrow G t) P := by
  induction h with
  | data d k =>
    show Good (fitData G d k) _
    exact fitData_cases G d k (fun v => Good v (Cl fun _ => False)) (fun m k' => Good.data m k')
      (fun m => (Good.maybe (Good.data m false)).congr cl_cl)
  | pair h₁ h₂ _ _ => exact Good.pair h₁ h₂
  | box h₁ _ => exact Good.box h₁
  | alt _ _ ih₁ ih₂ => exact Good.alt ih₁ ih₂
  | @maybe σ P h₁ ih =>
    show Good (opt (narrow G σ)) (Cl P)
    rcases opt_forms (narrow G σ) with ⟨a, _, e'⟩ | e
    · rw [e']; exact ih.congr (fun w => (good_closed ih w).symm)
    · rw [e]; exact Good.maybe ih
  | fn hf hdom tot ty _ _ => rw [narrow_fun hf]; exact Good.fn hf hdom tot ty

/-- A type of data, or of data or nothing. -/
def DataLike (σ : Val D) : Prop := (∃ d k, σ = .data d k) ∨ ∃ d k, σ = .maybe (.data d k)

/-- Anything fitted at a type of data is data, alternatives of data, or that or nothing. -/
theorem fit_dataLike {σ : Val D} (h : DataLike σ) : ∀ b : Val D, Cl (fun _ => False) (fit σ b)
  | .data d k => fitData_cases σ d k _ (fun _ _ => Cl.data _ _) (fun _ => Cl.maybe (Cl.data _ _))
  | .alt a b => Cl.alt (fit_dataLike h a) (fit_dataLike h b)
  | .maybe a => Cl.opt (fit_dataLike h a)
  | .pair a b => by
    rcases h with ⟨d, k, rfl⟩ | ⟨d, k, rfl⟩
    · exact Cl.data _ _
    · exact Cl.maybe (Cl.data _ _)
  | .box a => by
    rcases h with ⟨d, k, rfl⟩ | ⟨d, k, rfl⟩
    · exact Cl.data _ _
    · exact Cl.maybe (Cl.data _ _)
  | .clo d e ρ => by
    rcases h with ⟨d, k, rfl⟩ | ⟨d, k, rfl⟩
    · exact Cl.data _ _
    · exact Cl.maybe (Cl.data _ _)
  | .cast g t => by
    rcases h with ⟨d, k, rfl⟩ | ⟨d, k, rfl⟩
    · exact Cl.data _ _
    · exact Cl.maybe (Cl.data _ _)
  | .arrow a b => by
    rcases h with ⟨d, k, rfl⟩ | ⟨d, k, rfl⟩
    · exact Cl.data _ _
    · exact Cl.maybe (Cl.data _ _)
  | .some t => by
    rcases h with ⟨d, k, rfl⟩ | ⟨d, k, rfl⟩
    · exact Cl.data _ _
    · exact Cl.maybe (Cl.data _ _)

/-- `σ'` is `σ`, or `σ` narrowed. -/
def Nar (σ σ' : Val D) : Prop := σ' = σ ∨ ∃ G, σ' = narrow G σ

theorem nar_data {d : D} {k : Bool} {σ' : Val D} (h : Nar (.data d k) σ') : DataLike σ' := by
  rcases h with rfl | ⟨G, rfl⟩
  · exact Or.inl ⟨_, _, rfl⟩
  · show DataLike (fitData G d k)
    exact fitData_cases G d k DataLike (fun _ _ => Or.inl ⟨_, _, rfl⟩)
      (fun _ => Or.inr ⟨_, _, rfl⟩)

theorem nar_same {σ σ' : Val D} (h : Nar σ σ') (hs : ∀ G, narrow G σ = σ) : σ' = σ := by
  rcases h with rfl | ⟨G, rfl⟩
  · rfl
  · exact hs G

theorem nar_alt {σ₁ σ₂ σ' : Val D} (h : Nar (.alt σ₁ σ₂) σ') :
    ∃ a b, σ' = .alt a b ∧ Nar σ₁ a ∧ Nar σ₂ b := by
  rcases h with rfl | ⟨G, rfl⟩
  · exact ⟨_, _, rfl, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨_, _, rfl, Or.inr ⟨G, rfl⟩, Or.inr ⟨G, rfl⟩⟩

theorem nar_maybe {σ₁ σ' : Val D} (h : Nar (.maybe σ₁) σ') :
    (∃ a, σ' = .maybe a ∧ Nar σ₁ a) ∨ Nar σ₁ σ' := by
  rcases h with rfl | ⟨G, rfl⟩
  · exact Or.inl ⟨_, rfl, Or.inl rfl⟩
  · show (∃ a, opt (narrow G σ₁) = .maybe a ∧ Nar σ₁ a) ∨ Nar σ₁ (opt (narrow G σ₁))
    rcases opt_forms (narrow G σ₁) with ⟨a, _, e'⟩ | e
    · rw [e']; exact Or.inr (Or.inr ⟨G, rfl⟩)
    · rw [e]; exact Or.inl ⟨_, rfl, Or.inr ⟨G, rfl⟩⟩

/-! ## Refitting -/

/-- A function restricted to one type, restricted again to another function type, is a member
of it, when members of the domains and of the result types refit. -/
theorem refit_fn {u w g : Val D} {PA QA : Val D → Prop} {PB QB : Val D → Val D → Val D → Prop}
    (totu : ∀ p, PA p → ∃ s, Res u p s)
    (hdom : ∀ d, QA d → PA (fit (Val.cast g u).dom d))
    (hres : ∀ d s sw, QA d → Res u (fit (Val.cast g u).dom d) s → Res w d sw →
      ∀ x, PB (fit (Val.cast g u).dom d) s x → QB d sw (fit sw x))
    (hg : ∀ x, PA x → (∃ r, Apply g x r) ∧ ∀ r s, Apply g x r → Res u x s → PB x s (fit s r)) :
    ∀ d, QA d → (∃ r, Apply (.cast g u) d r) ∧
      ∀ r s, Apply (.cast g u) d r → Res w d s → QB d s (fit s r) := by
  intro d hd
  have hd' := hdom d hd
  obtain ⟨r₀, hr₀⟩ := (hg _ hd').1
  obtain ⟨s, hs⟩ := totu _ hd'
  refine ⟨⟨_, Apply.fn rfl (Run.cast hr₀ hs)⟩, fun r sw hr hsw => ?_⟩
  cases hr with
  | fn _ hrun =>
    cases hrun with
    | cast h₁ h₂ => exact hres d _ sw hd h₂ hsw _ ((hg _ hd').2 _ _ h₁ h₂)
    | other h => simp [Val.isFun] at h

/-- A member of one good type, fitted at another, is a member of that one; and back, also when
the type is narrowed. -/
theorem refit {σ : Val D} {P : Val D → Prop} (hσ : Good σ P) :
    ∀ {τ : Val D} {Q : Val D → Prop}, Good τ Q →
      (∀ b, P b → Q (fit τ b)) ∧ (∀ σ', Nar σ σ' → ∀ b, Q b → P (fit σ' b)) := by
  induction hσ with
  | data d k =>
    intro τ Q hτ
    exact ⟨fit_cl hτ (fun b hb => hb.elim), fun σ' hN b _ => fit_dataLike (nar_data hN) b⟩
  | pair g₁ g₂ ih₁ ih₂ =>
    intro τ Q hτ
    refine ⟨fit_cl hτ ?_, fun σ' hN => ?_⟩
    · rintro _ ⟨x, y, rfl, hx, hy⟩
      exact fitPair_mem hτ (fun h => (ih₁ h).1 x hx) (fun h => (ih₂ h).1 y hy)
    · rw [nar_same hN (fun _ => rfl)]
      refine back (Good.pair g₁ g₂) _ hτ ?_ ?_ ?_
      · intro τ₁ τ₂ Q₁ Q₂ h₁ h₂ x y hx hy
        exact mkPair_cl ⟨_, _, rfl, (ih₁ h₁).2 _ (Or.inl rfl) x hx,
          (ih₂ h₂).2 _ (Or.inl rfl) y hy⟩
      · intro τ₁ Q₁ h₁ x hx; exact Cl.data _ _
      · intro w PA PB hw hdom tot ty g hg; exact Cl.data _ _
  | box g₁ ih₁ =>
    intro τ Q hτ
    refine ⟨fit_cl hτ ?_, fun σ' hN => ?_⟩
    · rintro _ ⟨x, rfl, hx⟩
      exact fitBox_mem hτ (fun h => (ih₁ h).1 x hx)
    · rw [nar_same hN (fun _ => rfl)]
      refine back (Good.box g₁) _ hτ ?_ ?_ ?_
      · intro τ₁ τ₂ Q₁ Q₂ h₁ h₂ x y hx hy; exact Cl.data _ _
      · intro τ₁ Q₁ h₁ x hx
        exact mkBox_cl ⟨_, rfl, (ih₁ h₁).2 _ (Or.inl rfl) x hx⟩
      · intro w PA PB hw hdom tot ty g hg; exact Cl.data _ _
  | alt g₁ g₂ ih₁ ih₂ =>
    intro τ Q hτ
    refine ⟨fit_cl hτ (fun b hb => hb.elim (fun h => (ih₁ hτ).1 b h) (fun h => (ih₂ hτ).1 b h)),
      fun σ' hN => ?_⟩
    obtain ⟨a, b, rfl, ha, hb⟩ := nar_alt hN
    refine back (Good.alt g₁ g₂) _ hτ ?_ ?_ ?_
    · intro τ₁ τ₂ Q₁ Q₂ h₁ h₂ x y hx hy
      have hm : (Cl fun w => ∃ a b, w = Val.pair a b ∧ Q₁ a ∧ Q₂ b) (.pair x y) :=
        Cl.base ⟨_, _, rfl, hx, hy⟩
      exact Cl.alt (Cl.base (Or.inl ((ih₁ (Good.pair h₁ h₂)).2 a ha _ hm)))
        (Cl.base (Or.inr ((ih₂ (Good.pair h₁ h₂)).2 b hb _ hm)))
    · intro τ₁ Q₁ h₁ x hx
      have hm : (Cl fun w => ∃ a, w = Val.box a ∧ Q₁ a) (.box x) := Cl.base ⟨_, rfl, hx⟩
      exact Cl.alt (Cl.base (Or.inl ((ih₁ (Good.box h₁)).2 a ha _ hm)))
        (Cl.base (Or.inr ((ih₂ (Good.box h₁)).2 b hb _ hm)))
    · intro w PA PB hw hdom tot ty g hg
      have hgood := Good.fn hw hdom tot ty
      exact Cl.alt (Cl.base (Or.inl ((ih₁ hgood).2 a ha _ (Cl.base ⟨g, rfl, hg⟩))))
        (Cl.base (Or.inr ((ih₂ hgood).2 b hb _ (Cl.base ⟨g, rfl, hg⟩))))
  | maybe g₁ ih₁ =>
    intro τ Q hτ
    refine ⟨fit_cl hτ (fun b hb => (ih₁ hτ).1 b hb), fun σ' hN => ?_⟩
    rcases nar_maybe hN with ⟨a, rfl, ha⟩ | hN'
    · refine back (Good.maybe g₁) _ hτ ?_ ?_ ?_
      · intro τ₁ τ₂ Q₁ Q₂ h₁ h₂ x y hx hy
        have hm : (Cl fun w => ∃ a b, w = Val.pair a b ∧ Q₁ a ∧ Q₂ b) (.pair x y) :=
          Cl.base ⟨_, _, rfl, hx, hy⟩
        exact Cl.opt (Cl.base ((ih₁ (Good.pair h₁ h₂)).2 a ha _ hm))
      · intro τ₁ Q₁ h₁ x hx
        have hm : (Cl fun w => ∃ a, w = Val.box a ∧ Q₁ a) (.box x) := Cl.base ⟨_, rfl, hx⟩
        exact Cl.opt (Cl.base ((ih₁ (Good.box h₁)).2 a ha _ hm))
      · intro w PA PB hw hdom tot ty g hg
        exact Cl.opt (Cl.base ((ih₁ (Good.fn hw hdom tot ty)).2 a ha _ (Cl.base ⟨g, rfl, hg⟩)))
    · exact fun b hb => Cl.base ((ih₁ hτ).2 σ' hN' b hb)
  | @fn u PA PB hu hudom totu tyu ihdom ihres =>
    intro τ Q hτ
    refine ⟨fit_cl hτ ?_, fun σ' hN => ?_⟩
    · rintro _ ⟨g, rfl, hg⟩
      refine fitFn_mem hτ _ fun hw hfun => ?_
      obtain ⟨QA, QB, hwdom, totw, tyw, rfl⟩ := good_fn_inv hw hfun
      have hnar : Nar u.dom (Val.cast g u).dom := Or.inr ⟨g.dom, rfl⟩
      exact Cl.base ⟨_, rfl, refit_fn totu (fun d hd => (ihdom hwdom).2 _ hnar d hd)
        (fun d s sw hd hs hsw x hx =>
          (ihres _ s ((ihdom hwdom).2 _ hnar d hd) hs (tyw d sw hd hsw)).1 x hx) hg⟩
    · rw [nar_same hN (narrow_fun hu)]
      refine back (Good.fn hu hudom totu tyu) _ hτ ?_ ?_ ?_
      · intro τ₁ τ₂ Q₁ Q₂ h₁ h₂ x y hx hy
        have e : fit u (.pair x y) = .nothing := fitPair_fun hu _ _
        rw [e]; exact Cl.data _ _
      · intro τ₁ Q₁ h₁ x hx
        have e : fit u (.box x) = .nothing := fitBox_fun hu _
        rw [e]; exact Cl.data _ _
      · intro w QA QB hw hwdom totw tyw g hg
        have e : fit u (.cast g w) = mkCast (.cast g w) u := fitFn_fun hu _
        rw [e]
        have hwn := good_narrow hwdom g.dom
        refine mkCast_cases _ _ _ (Cl.data _ _) ?_ (Cl.maybe ?_) <;>
          exact Cl.base ⟨_, rfl, refit_fn totw (fun x hx => (ihdom hwn).1 x hx)
            (fun x s su hx hs hsu y hy =>
              (ihres x su hx hsu (tyw _ s ((ihdom hwn).1 x hx) hs)).2 _ (Or.inl rfl) y hy) hg⟩

/-! ## Good values -/

theorem isGood_data (d : D) (k : Bool) : IsGood (.data d k : Val D) := ⟨_, .data d k⟩

theorem isGood_nothing : IsGood (Val.nothing : Val D) := isGood_data _ _

theorem isGood_pair {a b : Val D} (ha : IsGood a) (hb : IsGood b) : IsGood (.pair a b) := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact ⟨_, .pair ha hb⟩

theorem isGood_box {a : Val D} (ha : IsGood a) : IsGood (.box a) := by
  obtain ⟨_, ha⟩ := ha
  exact ⟨_, .box ha⟩

theorem isGood_alt {a b : Val D} (ha : IsGood a) (hb : IsGood b) : IsGood (.alt a b) := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact ⟨_, .alt ha hb⟩

theorem isGood_maybe {a : Val D} (ha : IsGood a) : IsGood (.maybe a) := by
  obtain ⟨_, ha⟩ := ha
  exact ⟨_, .maybe ha⟩

theorem isGood_opt {v : Val D} (h : IsGood v) : IsGood (opt v) := by
  cases v with
  | data d k => exact isGood_maybe h
  | maybe a => exact h
  | pair a b => exact isGood_maybe h
  | box a => exact isGood_maybe h
  | alt a b => exact isGood_maybe h
  | clo d e ρ => exact isGood_maybe h
  | cast g t => exact isGood_maybe h
  | arrow a b => exact isGood_maybe h
  | some t => exact isGood_maybe h

/-- A function is good when its domain is, it gives a result type for every member of its
domain, and those are good. -/
theorem isGood_fn {f : Val D} (hf : f.isFun = true) {PA : Val D → Prop} (hdom : Good f.dom PA)
    (tot : ∀ p, PA p → ∃ s, Res f p s) (ty : ∀ p s, PA p → Res f p s → IsGood s) : IsGood f := by
  classical
  let PB : Val D → Val D → Val D → Prop := fun _ s =>
    if h : IsGood s then Classical.choose h else fun _ => False
  refine ⟨_, Good.fn (PB := PB) hf hdom tot fun p s hp hs => ?_⟩
  have h := ty p s hp hs
  show Good s (if h : IsGood s then Classical.choose h else fun _ => False)
  split
  · exact Classical.choose_spec _
  · contradiction

/-- A member of a good type is a good value. -/
theorem members_good {τ : Val D} {P : Val D → Prop} (h : Good τ P) : ∀ w, P w → IsGood w := by
  induction h with
  | data d k =>
    exact Cl.all (fun _ _ => isGood_data _ _) (fun _ _ => isGood_alt) (fun _ => isGood_maybe)
      (fun _ h => h.elim)
  | pair _ _ ih₁ ih₂ =>
    refine Cl.all (fun _ _ => isGood_data _ _) (fun _ _ => isGood_alt) (fun _ => isGood_maybe) ?_
    rintro _ ⟨a, b, rfl, ha, hb⟩
    exact isGood_pair (ih₁ a ha) (ih₂ b hb)
  | box _ ih =>
    refine Cl.all (fun _ _ => isGood_data _ _) (fun _ _ => isGood_alt) (fun _ => isGood_maybe) ?_
    rintro _ ⟨a, rfl, ha⟩
    exact isGood_box (ih a ha)
  | alt _ _ ih₁ ih₂ =>
    exact Cl.all (fun _ _ => isGood_data _ _) (fun _ _ => isGood_alt) (fun _ => isGood_maybe)
      (fun b hb => hb.elim (ih₁ b) (ih₂ b))
  | maybe _ ih =>
    exact Cl.all (fun _ _ => isGood_data _ _) (fun _ _ => isGood_alt) (fun _ => isGood_maybe) ih
  | @fn f PA PB hf hdom tot ty _ ihres =>
    refine Cl.all (fun _ _ => isGood_data _ _) (fun _ _ => isGood_alt) (fun _ => isGood_maybe) ?_
    rintro _ ⟨g, rfl, hg⟩
    refine isGood_fn (f := .cast g f) rfl (PA := PA) (good_narrow hdom _) ?_ ?_
    · intro p hp
      obtain ⟨r, hr⟩ := (hg p hp).1
      obtain ⟨s, hs⟩ := tot p hp
      exact ⟨_, Res.other rfl (Run.cast hr hs)⟩
    · intro p s' hp hres
      cases hres with
      | other _ hrun =>
        cases hrun with
        | cast hr hs => exact ihres p _ hp hs _ ((hg p hp).2 _ _ hr hs)
        | other h => simp [Val.isFun] at h

/-! ## Results of a function -/

/-- For a function type other than an arrow, the result type is the result. -/
theorem res_run {f p s : Val D} (hf : f.isArrow = false) : Res f p s ↔ Run f p s :=
  ⟨fun h => by
      cases h with
      | arrow => simp [Val.isArrow] at hf
      | other _ h => exact h,
    Res.other hf⟩

/-- What holds of the result types of a function and of nothing, and passes to "or nothing",
holds of its results. -/
theorem run_all {f p : Val D} {X : Val D → Prop} (hres : ∀ s, Res f p s → X s)
    (hn : X .nothing) (hopt : ∀ s, X s → X (opt s)) : ∀ r, Run f p r → X r := by
  intro r h
  cases h with
  | clo_none hp => exact hn
  | clo hp h₁ => exact hres _ (Res.other rfl (Run.clo hp h₁))
  | clo_maybe hn' hp h₁ => exact hres _ (Res.other rfl (Run.clo_maybe hn' hp h₁))
  | arrow_none hp => exact hn
  | arrow hp => exact hres _ Res.arrow
  | arrow_maybe _ _ => exact hopt _ (hres _ Res.arrow)
  | cast h₁ h₂ => exact hres _ (Res.other rfl (Run.cast h₁ h₂))
  | some_none hp => exact hn
  | some hn' h₁ => exact hres _ (Res.other rfl (Run.some hn' h₁))
  | other ht => exact hn

/-- A function that gives a result type gives a result. -/
theorem run_total {f p : Val D} (hf : f.isFun = true) (h : ∃ s, Res f p s) : ∃ r, Run f p r := by
  cases f with
  | arrow a b =>
    rcases Classical.em p.absent with hn | hn
    · exact ⟨_, Run.arrow_none hn⟩
    · rcases Classical.em p.present with hp | hp
      · exact ⟨_, Run.arrow hp⟩
      · exact ⟨_, Run.arrow_maybe hn hp⟩
  | clo d e ρ => obtain ⟨s, hs⟩ := h; exact ⟨s, (res_run rfl).mp hs⟩
  | cast g t => obtain ⟨s, hs⟩ := h; exact ⟨s, (res_run rfl).mp hs⟩
  | some t => obtain ⟨s, hs⟩ := h; exact ⟨s, (res_run rfl).mp hs⟩
  | data d k => simp [Val.isFun] at hf
  | pair a b => simp [Val.isFun] at hf
  | box a => simp [Val.isFun] at hf
  | alt a b => simp [Val.isFun] at hf
  | maybe a => simp [Val.isFun] at hf

/-- Applying a function is running it on the part of the argument that fits. -/
theorem apply_fn_inv {f a r : Val D} (hf : f.isFun = true) (h : Apply f a r) :
    Run f (fit f.dom a) r := by
  cases h with
  | fn _ h => exact h
  | alt _ _ => simp [Val.isFun] at hf
  | maybe _ => simp [Val.isFun] at hf
  | data => simp [Val.isFun] at hf
  | pair => simp [Val.isFun] at hf
  | box => simp [Val.isFun] at hf

theorem fit_opt_mem {τ : Val D} {Q : Val D → Prop} (hτ : Good τ Q) {v : Val D}
    (h : Q (fit τ v)) : Q (fit τ (opt v)) := by
  cases v with
  | data d k => exact members_opt hτ h
  | maybe a => exact h
  | pair a b => exact members_opt hτ h
  | box a => exact members_opt hτ h
  | alt a b => exact members_opt hτ h
  | clo d e ρ => exact members_opt hτ h
  | cast g t => exact members_opt hτ h
  | arrow a b => exact members_opt hτ h
  | some t => exact members_opt hτ h

/-! ## Good values fit -/

/-- A good value, fitted at a good type, is a member of it. -/
theorem good_fits {v : Val D} {P : Val D → Prop} (hv : Good v P) :
    ∀ {τ : Val D} {Q : Val D → Prop}, Good τ Q → Q (fit τ v) := by
  induction hv with
  | data d k => intro τ Q hτ; exact members_fitData hτ _ _ _
  | pair _ _ ih₁ ih₂ => intro τ Q hτ; exact fitPair_mem hτ (fun h => ih₁ h) (fun h => ih₂ h)
  | box _ ih => intro τ Q hτ; exact fitBox_mem hτ (fun h => ih h)
  | alt _ _ ih₁ ih₂ => intro τ Q hτ; exact members_alt hτ (ih₁ hτ) (ih₂ hτ)
  | maybe _ ih => intro τ Q hτ; exact members_opt hτ (ih hτ)
  | @fn f PA PB hf hdom tot ty _ ihres =>
    intro τ Q hτ
    rw [fit_fun hf]
    refine fitFn_mem hτ f fun hw hfun => ?_
    obtain ⟨QA, QB, hwdom, totw, tyw, rfl⟩ := good_fn_inv hw hfun
    refine Cl.base ⟨f, rfl, fun b hb => ?_⟩
    have hb' : PA (fit f.dom b) := (refit hwdom hdom).1 b hb
    obtain ⟨r, hr⟩ := run_total hf (tot _ hb')
    refine ⟨⟨r, Apply.fn hf hr⟩, fun r' s hr' hs => ?_⟩
    have hs_good := tyw b s hb hs
    exact run_all (X := fun r => QB b s (fit s r)) (fun s' hs' => ihres _ _ hb' hs' hs_good)
      (members_fitData hs_good _ _ _) (fun _ h => fit_opt_mem hs_good h) r' (apply_fn_inv hf hr')

/-- A good value fitted at a good type is a good value. -/
theorem isGood_fit {t v : Val D} (ht : IsGood t) (hv : IsGood v) : IsGood (fit t v) := by
  obtain ⟨_, ht⟩ := ht
  obtain ⟨_, hv⟩ := hv
  exact members_good ht _ (good_fits hv ht)

/-! ## A good value moved is good -/

theorem cl_congr {C C' : Val D → Prop} (e : ∀ w, C w ↔ C' w) (w : Val D) : Cl C w ↔ Cl C' w :=
  ⟨Cl.mono fun v => (e v).mp, Cl.mono fun v => (e v).mpr⟩

theorem Cl.shift {C : Val D → Prop} (j : Int) {v : Val D} (h : Cl C v) :
    Cl (fun x => C (shiftV (-j) x)) (shiftV j v) := by
  induction h with
  | data d k => exact Cl.data _ _
  | @base v hc =>
    refine Cl.base ?_
    show C (shiftV (-j) (shiftV j v))
    rw [shiftV_cancel]; exact hc
  | alt _ _ iha ihb => exact Cl.alt iha ihb
  | maybe _ ih => exact Cl.maybe ih

theorem cl_shift_iff {C : Val D → Prop} (k : Int) (w : Val D) :
    Cl C (shiftV (-k) w) ↔ Cl (fun x => C (shiftV (-k) x)) w := by
  constructor
  · intro h
    have h' := Cl.shift k h
    rwa [shiftV_cancel'] at h'
  · intro h
    refine Cl.mono (fun v hv => ?_) (Cl.shift (-k) h)
    have hv' : C (shiftV (-k) (shiftV (- -k) v)) := hv
    rw [Int.neg_neg, shiftV_cancel] at hv'
    exact hv'

/-- A good value moved `k` levels is good, and its members are the members moved. -/
theorem good_shift (k : Int) {v : Val D} {P : Val D → Prop} (h : Good v P) :
    Good (shiftV k v) (fun w => P (shiftV (-k) w)) := by
  induction h with
  | data d m =>
    exact (Good.data (sh k d) m).congr fun w => (cl_shift_iff (C := fun _ => False) k w).symm
  | @pair σ ρ P Q _ _ ih₁ ih₂ =>
    have key : ∀ x : Val D,
        (∃ a b, x = .pair a b ∧ P (shiftV (-k) a) ∧ Q (shiftV (-k) b)) ↔
          (∃ a b, shiftV (-k) x = .pair a b ∧ P a ∧ Q b) := by
      intro x; constructor
      · rintro ⟨a, b, rfl, ha, hb⟩; exact ⟨_, _, rfl, ha, hb⟩
      · rintro ⟨a, b, h, ha, hb⟩
        refine ⟨shiftV k a, shiftV k b, ?_, ?_, ?_⟩
        · rw [shiftV_eq_iff.mp h, Int.neg_neg]; rfl
        · rw [shiftV_cancel]; exact ha
        · rw [shiftV_cancel]; exact hb
    exact (Good.pair ih₁ ih₂).congr fun w => Iff.trans (cl_congr key w)
      (cl_shift_iff (C := fun w => ∃ a b, w = .pair a b ∧ P a ∧ Q b) k w).symm
  | @box σ P _ ih =>
    have key : ∀ x : Val D,
        (∃ a, x = .box a ∧ P (shiftV (-k) a)) ↔ (∃ a, shiftV (-k) x = .box a ∧ P a) := by
      intro x; constructor
      · rintro ⟨a, rfl, ha⟩; exact ⟨_, rfl, ha⟩
      · rintro ⟨a, h, ha⟩
        refine ⟨shiftV k a, ?_, ?_⟩
        · rw [shiftV_eq_iff.mp h, Int.neg_neg]; rfl
        · rw [shiftV_cancel]; exact ha
    exact (Good.box ih).congr fun w => Iff.trans (cl_congr key w)
      (cl_shift_iff (C := fun w => ∃ a, w = .box a ∧ P a) k w).symm
  | @alt σ ρ P Q _ _ ih₁ ih₂ =>
    exact (Good.alt ih₁ ih₂).congr fun w => (cl_shift_iff (C := fun w => P w ∨ Q w) k w).symm
  | @maybe σ P _ ih => exact (Good.maybe ih).congr fun w => (cl_shift_iff (C := P) k w).symm
  | @fn f PA PB hf hdom tot ty ihdom ihres =>
    have hgood : Good (shiftV k f) _ :=
      Good.fn (f := shiftV k f) (PA := fun p => PA (shiftV (-k) p))
        (PB := fun p s w => PB (shiftV (-k) p) (shiftV (-k) s) (shiftV (-k) w))
        (by rw [isFun_shiftV]; exact hf)
        (by rw [dom_shiftV]; exact ihdom)
        (fun p hp => by
          obtain ⟨s, hs⟩ := tot _ hp
          have hs' := Res.shift k hs
          rw [shiftV_cancel'] at hs'
          exact ⟨_, hs'⟩)
        (fun p s hp hs => by
          have h' := ihres _ _ hp (Res.unshift hs)
          rwa [shiftV_cancel'] at h')
    have key : ∀ x : Val D,
        (∃ g, x = .cast g (shiftV k f) ∧
          ∀ b, PA (shiftV (-k) b) → (∃ r, Apply g b r) ∧
            ∀ r s, Apply g b r → Res (shiftV k f) b s →
              PB (shiftV (-k) b) (shiftV (-k) s) (shiftV (-k) (fit s r))) ↔
        (∃ g, shiftV (-k) x = .cast g f ∧
          ∀ b, PA b → (∃ r, Apply g b r) ∧
            ∀ r s, Apply g b r → Res f b s → PB b s (fit s r)) := by
      intro x; constructor
      · rintro ⟨g, rfl, hg⟩
        refine ⟨shiftV (-k) g, ?_, fun b hb => ?_⟩
        · show Val.cast (shiftV (-k) g) (shiftV (-k) (shiftV k f)) = _
          rw [shiftV_cancel]
        · have hb' : PA (shiftV (-k) (shiftV k b)) := by rw [shiftV_cancel]; exact hb
          obtain ⟨⟨r, hr⟩, hall⟩ := hg _ hb'
          constructor
          · have hr' := Apply.shift (-k) hr
            rw [shiftV_cancel] at hr'
            exact ⟨_, hr'⟩
          · intro r' s' hr' hs'
            have hr'' := Apply.shift k hr'
            rw [shiftV_cancel'] at hr''
            have h₁ := hall _ _ hr'' (Res.shift k hs')
            rwa [shiftV_cancel, shiftV_cancel, fit_shiftV, shiftV_cancel] at h₁
      · rintro ⟨g, h, hg⟩
        refine ⟨shiftV k g, ?_, fun b hb => ?_⟩
        · rw [shiftV_eq_iff.mp h, Int.neg_neg]; rfl
        · obtain ⟨⟨r, hr⟩, hall⟩ := hg _ hb
          constructor
          · have hr' := Apply.shift k hr
            rw [shiftV_cancel'] at hr'
            exact ⟨_, hr'⟩
          · intro r' s' hr' hs'
            have h₁ := hall _ _ (Apply.unshift hr') (Res.unshift hs')
            rwa [fit_shiftV] at h₁
    exact hgood.congr fun w => Iff.trans (cl_congr key w)
      (cl_shift_iff (C := fun w => ∃ g, w = .cast g f ∧
        ∀ b, PA b → (∃ r, Apply g b r) ∧
          ∀ r s, Apply g b r → Res f b s → PB b s (fit s r)) k w).symm

theorem isGood_shift (k : Int) {v : Val D} (h : IsGood v) : IsGood (shiftV k v) := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, good_shift k h⟩

/-! ## Parts of good values are good -/

theorem isGood_pair_inv {a b : Val D} (h : IsGood (.pair a b)) : IsGood a ∧ IsGood b := by
  obtain ⟨_, h⟩ := h
  cases h with
  | pair h₁ h₂ => exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩
  | fn hf _ _ _ => simp [Val.isFun] at hf

theorem isGood_box_inv {a : Val D} (h : IsGood (.box a)) : IsGood a := by
  obtain ⟨_, h⟩ := h
  cases h with
  | box h₁ => exact ⟨_, h₁⟩
  | fn hf _ _ _ => simp [Val.isFun] at hf

theorem isGood_alt_inv {a b : Val D} (h : IsGood (.alt a b)) : IsGood a ∧ IsGood b := by
  obtain ⟨_, h⟩ := h
  cases h with
  | alt h₁ h₂ => exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩
  | fn hf _ _ _ => simp [Val.isFun] at hf

theorem isGood_maybe_inv {a : Val D} (h : IsGood (.maybe a)) : IsGood a := by
  obtain ⟨_, h⟩ := h
  cases h with
  | maybe h₁ => exact ⟨_, h₁⟩
  | fn hf _ _ _ => simp [Val.isFun] at hf

theorem isGood_dom : ∀ v : Val D, IsGood v → IsGood v.dom
  | .data _ _, _ => isGood_nothing
  | .pair _ _, _ => isGood_nothing
  | .box _, _ => isGood_nothing
  | .alt a b, h =>
    isGood_alt (isGood_dom a (isGood_alt_inv h).1) (isGood_dom b (isGood_alt_inv h).2)
  | .maybe a, h => isGood_maybe (isGood_dom a (isGood_maybe_inv h))
  | .clo _ _ _, ⟨_, h⟩ => by obtain ⟨_, _, hdom, _⟩ := good_fn_inv h rfl; exact ⟨_, hdom⟩
  | .cast _ _, ⟨_, h⟩ => by obtain ⟨_, _, hdom, _⟩ := good_fn_inv h rfl; exact ⟨_, hdom⟩
  | .arrow _ _, ⟨_, h⟩ => by obtain ⟨_, _, hdom, _⟩ := good_fn_inv h rfl; exact ⟨_, hdom⟩
  | .some _, ⟨_, h⟩ => by obtain ⟨_, _, hdom, _⟩ := good_fn_inv h rfl; exact ⟨_, hdom⟩

theorem isGood_fst : ∀ v : Val D, IsGood v → IsGood v.fst
  | .pair _ _, h => (isGood_pair_inv h).1
  | .alt a b, h =>
    isGood_alt (isGood_fst a (isGood_alt_inv h).1) (isGood_fst b (isGood_alt_inv h).2)
  | .maybe a, h => isGood_opt (isGood_fst a (isGood_maybe_inv h))
  | .data _ _, _ => isGood_data _ _
  | .box _, _ => isGood_nothing
  | .clo _ _ _, _ => isGood_nothing
  | .cast _ _, _ => isGood_nothing
  | .arrow _ _, _ => isGood_nothing
  | .some _, _ => isGood_nothing

theorem isGood_snd : ∀ v : Val D, IsGood v → IsGood v.snd
  | .pair _ _, h => (isGood_pair_inv h).2
  | .alt a b, h =>
    isGood_alt (isGood_snd a (isGood_alt_inv h).1) (isGood_snd b (isGood_alt_inv h).2)
  | .maybe a, h => isGood_opt (isGood_snd a (isGood_maybe_inv h))
  | .data _ _, _ => isGood_data _ _
  | .box _, _ => isGood_nothing
  | .clo _ _ _, _ => isGood_nothing
  | .cast _ _, _ => isGood_nothing
  | .arrow _ _, _ => isGood_nothing
  | .some _, _ => isGood_nothing

theorem isGood_unbox : ∀ v : Val D, IsGood v → IsGood v.unbox
  | .box _, h => isGood_box_inv h
  | .alt a b, h =>
    isGood_alt (isGood_unbox a (isGood_alt_inv h).1) (isGood_unbox b (isGood_alt_inv h).2)
  | .maybe a, h => isGood_opt (isGood_unbox a (isGood_maybe_inv h))
  | .data _ _, _ => isGood_data _ _
  | .pair _ _, _ => isGood_nothing
  | .clo _ _ _, _ => isGood_nothing
  | .cast _ _, _ => isGood_nothing
  | .arrow _ _, _ => isGood_nothing
  | .some _, _ => isGood_nothing

theorem isGood_lookup (ρ : Val D) : ∀ i : Nat, IsGood ρ → IsGood (lookup ρ i) := by
  induction ρ with
  | pair x ρ _ ih =>
    intro i h
    cases i with
    | zero => exact (isGood_pair_inv h).1
    | succ i => exact ih i (isGood_pair_inv h).2
  | data d m => intro i _; exact isGood_nothing
  | box a => intro i _; exact isGood_nothing
  | alt a b => intro i _; exact isGood_nothing
  | maybe a ih => intro i h; exact isGood_opt (ih i (isGood_maybe_inv h))
  | clo d e ρ => intro i _; exact isGood_nothing
  | cast g t => intro i _; exact isGood_nothing
  | arrow a b => intro i _; exact isGood_nothing
  | some t => intro i _; exact isGood_nothing

/-! ## Applying -/

/-- A good function applied to a good argument has a result, and its results are good. -/
theorem apply_fun_total {f : Val D} (hf : f.isFun = true) (hg : IsGood f) {a : Val D}
    (ha : IsGood a) : (∃ r, Apply f a r) ∧ ∀ r, Apply f a r → IsGood r := by
  obtain ⟨_, hg⟩ := hg
  obtain ⟨_, ha⟩ := ha
  obtain ⟨QA, QB, hdom, tot, ty, _⟩ := good_fn_inv hg hf
  have hp := good_fits ha hdom
  obtain ⟨r, hr⟩ := run_total hf (tot _ hp)
  refine ⟨⟨r, Apply.fn hf hr⟩, fun r' hr' => ?_⟩
  exact run_all (X := IsGood) (fun s hs => ⟨_, ty _ _ hp hs⟩) isGood_nothing
    (fun _ => isGood_opt) r' (apply_fn_inv hf hr')

/-- Any good value applied to a good argument has a result, and its results are good. -/
theorem apply_total : ∀ (f : Val D), IsGood f → ∀ a : Val D, IsGood a →
    (∃ r, Apply f a r) ∧ ∀ r, Apply f a r → IsGood r
  | .data _ _, _, _, _ =>
    ⟨⟨_, Apply.data⟩, fun _ h => by
      cases h with
      | data => exact isGood_data _ _
      | fn hf _ => simp [Val.isFun] at hf⟩
  | .pair _ _, _, _, _ =>
    ⟨⟨_, Apply.pair⟩, fun _ h => by
      cases h with
      | pair => exact isGood_nothing
      | fn hf _ => simp [Val.isFun] at hf⟩
  | .box _, _, _, _ =>
    ⟨⟨_, Apply.box⟩, fun _ h => by
      cases h with
      | box => exact isGood_nothing
      | fn hf _ => simp [Val.isFun] at hf⟩
  | .alt u v, hs, a, ha => by
    obtain ⟨⟨x, hx⟩, hxs⟩ := apply_total u (isGood_alt_inv hs).1 a ha
    obtain ⟨⟨y, hy⟩, hys⟩ := apply_total v (isGood_alt_inv hs).2 a ha
    refine ⟨⟨_, Apply.alt hx hy⟩, fun r h => ?_⟩
    cases h with
    | alt h₁ h₂ => exact isGood_alt (hxs _ h₁) (hys _ h₂)
    | fn hf _ => simp [Val.isFun] at hf
  | .maybe u, hs, a, ha => by
    obtain ⟨⟨x, hx⟩, hxs⟩ := apply_total u (isGood_maybe_inv hs) a ha
    refine ⟨⟨_, Apply.maybe hx⟩, fun r h => ?_⟩
    cases h with
    | maybe h₁ => exact isGood_opt (hxs _ h₁)
    | fn hf _ => simp [Val.isFun] at hf
  | .clo _ _ _, hs, _, ha => apply_fun_total rfl hs ha
  | .cast _ _, hs, _, ha => apply_fun_total rfl hs ha
  | .arrow _ _, hs, _, ha => apply_fun_total rfl hs ha
  | .some _, hs, _, ha => apply_fun_total rfl hs ha

/-- What a good value is when it is something is good. -/
theorem isGood_sure : ∀ {v : Val D}, IsGood v → IsGood v.sure
  | .maybe a, h => isGood_sure (v := a) (isGood_maybe_inv h)
  | .data _ _, h => h
  | .pair _ _, h => h
  | .box _, h => h
  | .alt _ _, h => h
  | .clo _ _ _, h => h
  | .cast _ _, h => h
  | .arrow _ _, h => h
  | .some _, h => h

/-! ## Every term has a result -/

/-- A closure is good when its domain is and its body, on every good parameter, has a result
and good results. -/
theorem isGood_clo {d : Val D} {e : Term D} {ρ : Val D} (hd : IsGood d)
    (hbody : ∀ p, IsGood p →
      (∃ r, Eval e (.pair p ρ) r) ∧ ∀ r, Eval e (.pair p ρ) r → IsGood r) :
    IsGood (.clo d e ρ) := by
  obtain ⟨PA, hPA⟩ := hd
  refine isGood_fn (f := .clo d e ρ) rfl (PA := PA) hPA ?_ ?_
  · intro p hp
    rcases Classical.em p.absent with hn | hn
    · exact ⟨_, Res.other rfl (Run.clo_none hn)⟩
    · rcases Classical.em p.present with hpr | hpr
      · obtain ⟨⟨r, hr⟩, _⟩ := hbody p (members_good hPA p hp)
        exact ⟨r, Res.other rfl (Run.clo hpr hr)⟩
      · obtain ⟨⟨r, hr⟩, _⟩ := hbody p.sure (isGood_sure (members_good hPA p hp))
        exact ⟨_, Res.other rfl (Run.clo_maybe hn hpr hr)⟩
  · intro p s hp hres
    have hb := hbody p (members_good hPA p hp)
    have hs := hbody p.sure (isGood_sure (members_good hPA p hp))
    cases hres with
    | other _ hrun =>
      cases hrun with
      | clo_none _ => exact isGood_nothing
      | clo _ h => exact hb.2 _ h
      | clo_maybe _ _ h => exact isGood_opt (hs.2 _ h)
      | other h => simp [Val.isFun] at h

/-- `A -> B` is good when `A` and `B` are. -/
theorem isGood_arrow {a b : Val D} (ha : IsGood a) (hb : IsGood b) : IsGood (.arrow a b) := by
  obtain ⟨PA, hPA⟩ := ha
  refine isGood_fn (f := .arrow a b) rfl (PA := PA) hPA (fun _ _ => ⟨b, Res.arrow⟩) ?_
  intro p s _ hres
  cases hres with
  | arrow => exact hb
  | other h _ => simp [Val.isArrow] at h

/-- A restricted function is good when the function and the type are. -/
theorem isGood_cast {g t : Val D} (hg : IsGood g) (ht : IsGood t) : IsGood (.cast g t) := by
  have key : ∃ PA, Good t.dom PA ∧
      ∀ p, PA p → (∃ s, Res t p s) ∧ ∀ s, Res t p s → IsGood s := by
    cases hfun : t.isFun with
    | true =>
      obtain ⟨_, ht'⟩ := ht
      obtain ⟨QA, QB, hdom, tot, ty, _⟩ := good_fn_inv ht' hfun
      exact ⟨QA, hdom, fun p hp => ⟨tot p hp, fun s hs => ⟨_, ty p s hp hs⟩⟩⟩
    | false =>
      obtain ⟨PA, hPA⟩ := isGood_dom t ht
      have harrow : t.isArrow = false := by
        cases t <;> first | rfl | simp [Val.isFun] at hfun
      refine ⟨PA, hPA, fun p _ => ⟨⟨_, Res.other harrow (Run.other hfun)⟩, fun s hs => ?_⟩⟩
      cases hs with
      | arrow => simp [Val.isFun] at hfun
      | other _ hrun =>
        cases hrun with
        | other _ => exact isGood_nothing
        | clo_none _ => simp [Val.isFun] at hfun
        | clo _ _ => simp [Val.isFun] at hfun
        | clo_maybe _ _ _ => simp [Val.isFun] at hfun
        | arrow_none _ => simp [Val.isFun] at hfun
        | arrow _ => simp [Val.isFun] at hfun
        | arrow_maybe _ _ => simp [Val.isFun] at hfun
        | cast _ _ => simp [Val.isFun] at hfun
        | some_none _ => simp [Val.isFun] at hfun
        | some _ _ => simp [Val.isFun] at hfun
  obtain ⟨PA, hPA, hres⟩ := key
  refine isGood_fn (f := .cast g t) rfl (PA := PA) (good_narrow hPA _) ?_ ?_
  · intro p hp
    obtain ⟨⟨r, hr⟩, _⟩ := apply_total g hg p (members_good hPA p hp)
    obtain ⟨s, hs⟩ := (hres p hp).1
    exact ⟨_, Res.other rfl (Run.cast hr hs)⟩
  · intro p s' hp hrs
    cases hrs with
    | other _ hrun =>
      cases hrun with
      | cast hr hs =>
        exact isGood_fit ((hres p hp).2 _ hs)
          ((apply_total g hg p (members_good hPA p hp)).2 _ hr)
      | other h => simp [Val.isFun] at h

theorem someOf_fun {f : Val D} (hf : f.isFun = true) : someOf f = .some f := by
  cases f <;> first | rfl | simp [Val.isFun] at hf

/-- Some function of a type whose result types have good somethings is good. -/
theorem isGood_some_of {t : Val D} {PA : Val D → Prop} (hdom : Good t.dom PA)
    (tot : ∀ p, PA p → ∃ s, Res t p s)
    (ty : ∀ p s, PA p → Res t p s → IsGood (someOf s)) : IsGood (.some t) := by
  refine isGood_fn (f := .some t) rfl (PA := PA) hdom ?_ ?_
  · intro p hp
    rcases Classical.em p.absent with hn | hn
    · exact ⟨_, Res.other rfl (Run.some_none hn)⟩
    · obtain ⟨s, hs⟩ := tot p hp
      exact ⟨_, Res.other rfl (Run.some hn hs)⟩
  · intro p s' hp hres
    cases hres with
    | other _ hrun =>
      cases hrun with
      | some_none _ => exact isGood_nothing
      | some _ hs => exact isGood_opt (ty p _ hp hs)
      | other h => simp [Val.isFun] at h

/-- Something of a good type is a good value. -/
theorem good_someOf {s : Val D} {P : Val D → Prop} (h : Good s P) : IsGood (someOf s) := by
  induction h with
  | data d k => exact isGood_data _ _
  | pair _ _ ih₁ ih₂ =>
    exact mkPair_cases _ _ IsGood isGood_nothing (isGood_pair ih₁ ih₂)
      (isGood_maybe (isGood_pair ih₁ ih₂))
  | box _ ih =>
    exact mkBox_cases _ IsGood isGood_nothing (isGood_box ih) (isGood_maybe (isGood_box ih))
  | alt _ _ ih₁ ih₂ => exact isGood_alt ih₁ ih₂
  | maybe _ ih => exact isGood_opt ih
  | @fn f PA PB hf hdom tot ty _ ihres =>
    rw [someOf_fun hf]
    exact isGood_some_of hdom tot ihres

/-- Some function of a good type is good. -/
theorem isGood_some {t : Val D} (ht : IsGood t) : IsGood (.some t) := by
  cases hfun : t.isFun with
  | true =>
    obtain ⟨_, ht'⟩ := ht
    have h := good_someOf ht'
    rwa [someOf_fun hfun] at h
  | false =>
    obtain ⟨PA, hPA⟩ := isGood_dom t ht
    have harrow : t.isArrow = false := by
      cases t <;> first | rfl | simp [Val.isFun] at hfun
    refine isGood_some_of hPA (fun p _ => ⟨_, Res.other harrow (Run.other hfun)⟩) ?_
    intro p s _ hs
    cases hs with
    | arrow => simp [Val.isFun] at hfun
    | other _ hrun =>
      cases hrun with
      | other _ => exact isGood_data _ _
      | clo_none _ => simp [Val.isFun] at hfun
      | clo _ _ => simp [Val.isFun] at hfun
      | clo_maybe _ _ _ => simp [Val.isFun] at hfun
      | arrow_none _ => simp [Val.isFun] at hfun
      | arrow _ => simp [Val.isFun] at hfun
      | arrow_maybe _ _ => simp [Val.isFun] at hfun
      | cast _ _ => simp [Val.isFun] at hfun
      | some_none _ => simp [Val.isFun] at hfun
      | some _ _ => simp [Val.isFun] at hfun

/-- In a good environment every term has a result, and its results are good. -/
theorem eval_total : ∀ (e : Term D) (ρ : Val D), IsGood ρ →
    (∃ r, Eval e ρ r) ∧ ∀ r, Eval e ρ r → IsGood r
  | .var i, ρ, hρ => ⟨⟨_, Eval.var i ρ⟩, fun _ h => by cases h; exact isGood_lookup ρ i hρ⟩
  | .const d, ρ, _ => ⟨⟨_, Eval.const d ρ⟩, fun _ h => by cases h; exact isGood_data d true⟩
  | .pair a b, ρ, hρ => by
    obtain ⟨⟨x, hx⟩, hxs⟩ := eval_total a ρ hρ
    obtain ⟨⟨y, hy⟩, hys⟩ := eval_total b ρ hρ
    refine ⟨⟨_, Eval.pair hx hy⟩, fun r h => ?_⟩
    cases h with
    | pair h₁ h₂ =>
      exact mkPair_cases _ _ IsGood isGood_nothing (isGood_pair (hxs _ h₁) (hys _ h₂))
        (isGood_maybe (isGood_pair (hxs _ h₁) (hys _ h₂)))
  | .fst e, ρ, hρ => by
    obtain ⟨⟨v, hv⟩, hvs⟩ := eval_total e ρ hρ
    refine ⟨⟨_, Eval.fst hv⟩, fun r h => ?_⟩
    cases h with
    | fst h₁ => exact isGood_fst _ (hvs _ h₁)
  | .snd e, ρ, hρ => by
    obtain ⟨⟨v, hv⟩, hvs⟩ := eval_total e ρ hρ
    refine ⟨⟨_, Eval.snd hv⟩, fun r h => ?_⟩
    cases h with
    | snd h₁ => exact isGood_snd _ (hvs _ h₁)
  | .box e, ρ, hρ => by
    obtain ⟨⟨v, hv⟩, hvs⟩ := eval_total e ρ hρ
    refine ⟨⟨_, Eval.box hv⟩, fun r h => ?_⟩
    cases h with
    | box h₁ =>
      exact mkBox_cases _ IsGood isGood_nothing (isGood_box (hvs _ h₁))
        (isGood_maybe (isGood_box (hvs _ h₁)))
  | .unbox e, ρ, hρ => by
    obtain ⟨⟨v, hv⟩, hvs⟩ := eval_total e ρ hρ
    refine ⟨⟨_, Eval.unbox hv⟩, fun r h => ?_⟩
    cases h with
    | unbox h₁ => exact isGood_unbox _ (hvs _ h₁)
  | .prim o a b, ρ, hρ => by
    obtain ⟨⟨x, hx⟩, _⟩ := eval_total a ρ hρ
    obtain ⟨⟨y, hy⟩, _⟩ := eval_total b ρ hρ
    refine ⟨⟨_, Eval.prim hx hy⟩, fun r h => ?_⟩
    cases h with
    | prim _ _ =>
      exact primV_cases _ _ _ IsGood (fun _ _ => isGood_data _ _)
        (fun _ => isGood_maybe (isGood_data _ _))
  | .sum a b, ρ, hρ => by
    obtain ⟨⟨x, hx⟩, hxs⟩ := eval_total a ρ hρ
    obtain ⟨⟨y, hy⟩, hys⟩ := eval_total b ρ hρ
    refine ⟨⟨_, Eval.sum hx hy⟩, fun r h => ?_⟩
    cases h with
    | sum h₁ h₂ => exact isGood_alt (hxs _ h₁) (hys _ h₂)
  | .ascribe e T, ρ, hρ => by
    obtain ⟨⟨v, hv⟩, hvs⟩ := eval_total e ρ hρ
    obtain ⟨⟨t, ht⟩, hts⟩ := eval_total T ρ hρ
    refine ⟨⟨_, Eval.ascribe hv ht⟩, fun r h => ?_⟩
    cases h with
    | ascribe h₁ h₂ => exact isGood_fit (hts _ h₂) (hvs _ h₁)
  | .define v e, ρ, hρ => by
    obtain ⟨⟨x, hx⟩, hxs⟩ := eval_total v ρ hρ
    obtain ⟨⟨r, hr⟩, _⟩ := eval_total e (.pair x ρ) (isGood_pair (hxs x hx) hρ)
    refine ⟨⟨r, Eval.define hx hr⟩, fun r' h => ?_⟩
    cases h with
    | define h₁ h₂ => exact (eval_total e _ (isGood_pair (hxs _ h₁) hρ)).2 _ h₂
  | .lam T e, ρ, hρ => by
    obtain ⟨⟨d, hd⟩, hds⟩ := eval_total T ρ hρ
    refine ⟨⟨_, Eval.lam hd⟩, fun r h => ?_⟩
    cases h with
    | lam h₁ =>
      exact isGood_clo (hds _ h₁) fun p hp => eval_total e (.pair p ρ) (isGood_pair hp hρ)
  | .arrow a b, ρ, hρ => by
    obtain ⟨⟨x, hx⟩, hxs⟩ := eval_total a ρ hρ
    obtain ⟨⟨y, hy⟩, hys⟩ := eval_total b ρ hρ
    refine ⟨⟨_, Eval.arrow hx hy⟩, fun r h => ?_⟩
    cases h with
    | arrow h₁ h₂ => exact isGood_arrow (hxs _ h₁) (hys _ h₂)
  | .app f a, ρ, hρ => by
    obtain ⟨⟨fv, hf⟩, hfs⟩ := eval_total f ρ hρ
    obtain ⟨⟨av, ha⟩, has⟩ := eval_total a ρ hρ
    obtain ⟨⟨r, hr⟩, _⟩ := apply_total fv (hfs fv hf) av (has av ha)
    refine ⟨⟨r, Eval.app hf ha hr⟩, fun r' h => ?_⟩
    cases h with
    | app h₁ h₂ h₃ => exact (apply_total _ (hfs _ h₁) _ (has _ h₂)).2 _ h₃
  | .fold f a, ρ, hρ => by
    obtain ⟨⟨fv, hf⟩, hfs⟩ := eval_total f ρ hρ
    obtain ⟨⟨av, ha⟩, _⟩ := eval_total a ρ hρ
    have hall : ∀ x : D, ∃ r, Apply fv (.data x true) r := fun x =>
      (apply_total fv (hfs fv hf) _ (isGood_data x true)).1
    have hsome : ∀ x : D, ∃ r, Apply fv (.data x false) r := fun x =>
      (apply_total fv (hfs fv hf) _ (isGood_data x false)).1
    refine ⟨⟨_, Eval.fold hf ha (fun x => Classical.choose_spec (hall x))
      (fun x => Classical.choose_spec (hsome x))⟩, fun r h => ?_⟩
    cases h with
    | fold _ _ _ _ =>
      exact foldV_cases _ _ _ IsGood (fun _ _ => isGood_data _ _)
        (fun _ => isGood_maybe (isGood_data _ _))
  | .moved k e, ρ, hρ => by
    obtain ⟨⟨v, hv⟩, hvs⟩ := eval_total e ρ hρ
    refine ⟨⟨_, Eval.moved hv⟩, fun r h => ?_⟩
    cases h with
    | moved h₁ => exact isGood_shift k (hvs _ h₁)

/-- Every value is good. -/
theorem all_good : ∀ v : Val D, IsGood v
  | .data d k => isGood_data d k
  | .pair a b => isGood_pair (all_good a) (all_good b)
  | .box a => isGood_box (all_good a)
  | .alt a b => isGood_alt (all_good a) (all_good b)
  | .maybe a => isGood_maybe (all_good a)
  | .clo d e ρ =>
    isGood_clo (all_good d) fun p hp => eval_total e (.pair p ρ) (isGood_pair hp (all_good ρ))
  | .cast g t => isGood_cast (all_good g) (all_good t)
  | .arrow a b => isGood_arrow (all_good a) (all_good b)
  | .some t => isGood_some (all_good t)

/-- Every term, in every environment, has a result: evaluation terminates [27.1]. -/
theorem terminates (e : Term D) (ρ : Val D) : ∃ r, Eval e ρ r :=
  (eval_total e ρ (all_good ρ)).1

/-! ## One result -/

mutual
  /-- A term has one result only: the rules are an evaluator. -/
  theorem Eval.det {e : Term D} {ρ r r' : Val D} (h : Eval e ρ r) (h' : Eval e ρ r') : r = r' :=
    match e, ρ, r, r', h, h' with
    | _, _, _, _, .var _ _, .var _ _ => rfl
    | _, _, _, _, .const _ _, .const _ _ => rfl
    | _, _, _, _, .pair h₁ h₂, .pair h₁' h₂' => by rw [Eval.det h₁ h₁', Eval.det h₂ h₂']
    | _, _, _, _, .fst h, .fst h' => by rw [Eval.det h h']
    | _, _, _, _, .snd h, .snd h' => by rw [Eval.det h h']
    | _, _, _, _, .box h, .box h' => by rw [Eval.det h h']
    | _, _, _, _, .unbox h, .unbox h' => by rw [Eval.det h h']
    | _, _, _, _, .prim h₁ h₂, .prim h₁' h₂' => by rw [Eval.det h₁ h₁', Eval.det h₂ h₂']
    | _, _, _, _, .sum h₁ h₂, .sum h₁' h₂' => by rw [Eval.det h₁ h₁', Eval.det h₂ h₂']
    | _, _, _, _, .ascribe h₁ h₂, .ascribe h₁' h₂' => by rw [Eval.det h₁ h₁', Eval.det h₂ h₂']
    | _, _, _, _, .define h₁ h₂, .define h₁' h₂' => by
      have e := Eval.det h₁ h₁'; subst e; exact Eval.det h₂ h₂'
    | _, _, _, _, .lam h, .lam h' => by rw [Eval.det h h']
    | _, _, _, _, .arrow h₁ h₂, .arrow h₁' h₂' => by rw [Eval.det h₁ h₁', Eval.det h₂ h₂']
    | _, _, _, _, .app h₁ h₂ h₃, .app h₁' h₂' h₃' => by
      have e₁ := Eval.det h₁ h₁'; have e₂ := Eval.det h₂ h₂'; subst e₁ e₂
      exact Apply.det h₃ h₃'
    | _, _, _, _, .fold (r := r) (s := s) h₁ h₂ h₃ h₄,
        .fold (r := r') (s := s') h₁' h₂' h₃' h₄' => by
      have e₁ := Eval.det h₁ h₁'; have e₂ := Eval.det h₂ h₂'; subst e₁ e₂
      have e : r = r' := funext fun x => Apply.det (h₃ x) (h₃' x)
      have e' : s = s' := funext fun x => Apply.det (h₄ x) (h₄' x)
      rw [e, e']
    | _, _, _, _, .moved h, .moved h' => by rw [Eval.det h h']
  termination_by structural h
  theorem Apply.det {f a r r' : Val D} (h : Apply f a r) (h' : Apply f a r') : r = r' :=
    match f, a, r, r', h, h' with
    | _, _, _, _, .fn _ h, .fn _ h' => Run.det h h'
    | _, _, _, _, .fn hf _, .alt _ _ => by simp [Val.isFun] at hf
    | _, _, _, _, .fn hf _, .maybe _ => by simp [Val.isFun] at hf
    | _, _, _, _, .fn hf _, .data => by simp [Val.isFun] at hf
    | _, _, _, _, .fn hf _, .pair => by simp [Val.isFun] at hf
    | _, _, _, _, .fn hf _, .box => by simp [Val.isFun] at hf
    | _, _, _, _, .alt _ _, .fn hf _ => by simp [Val.isFun] at hf
    | _, _, _, _, .maybe _, .fn hf _ => by simp [Val.isFun] at hf
    | _, _, _, _, .data, .fn hf _ => by simp [Val.isFun] at hf
    | _, _, _, _, .pair, .fn hf _ => by simp [Val.isFun] at hf
    | _, _, _, _, .box, .fn hf _ => by simp [Val.isFun] at hf
    | _, _, _, _, .alt h₁ h₂, .alt h₁' h₂' => by rw [Apply.det h₁ h₁', Apply.det h₂ h₂']
    | _, _, _, _, .maybe h₁, .maybe h₁' => by rw [Apply.det h₁ h₁']
    | _, _, _, _, .data, .data => rfl
    | _, _, _, _, .pair, .pair => rfl
    | _, _, _, _, .box, .box => rfl
  termination_by structural h
  theorem Run.det {f p r r' : Val D} (h : Run f p r) (h' : Run f p r') : r = r' :=
    match f, p, r, r', h, h' with
    | _, _, _, _, .clo_none _, .clo_none _ => rfl
    | _, _, _, _, .clo_none hn, .clo hp _ => absurd hp (not_present_of_absent hn)
    | _, _, _, _, .clo_none hn, .clo_maybe hn' _ _ => absurd hn hn'
    | _, _, _, _, .clo hp _, .clo_none hn => absurd hp (not_present_of_absent hn)
    | _, _, _, _, .clo _ h, .clo _ h' => Eval.det h h'
    | _, _, _, _, .clo hp _, .clo_maybe _ hp' _ => absurd hp hp'
    | _, _, _, _, .clo_maybe hn' _ _, .clo_none hn => absurd hn hn'
    | _, _, _, _, .clo_maybe _ hp' _, .clo hp _ => absurd hp hp'
    | _, _, _, _, .clo_maybe _ _ h, .clo_maybe _ _ h' => by rw [Eval.det h h']
    | _, _, _, _, .arrow_none _, .arrow_none _ => rfl
    | _, _, _, _, .arrow_none hn, .arrow hp => absurd hp (not_present_of_absent hn)
    | _, _, _, _, .arrow_none hn, .arrow_maybe hn' _ => absurd hn hn'
    | _, _, _, _, .arrow hp, .arrow_none hn => absurd hp (not_present_of_absent hn)
    | _, _, _, _, .arrow _, .arrow _ => rfl
    | _, _, _, _, .arrow hp, .arrow_maybe _ hp' => absurd hp hp'
    | _, _, _, _, .arrow_maybe hn' _, .arrow_none hn => absurd hn hn'
    | _, _, _, _, .arrow_maybe _ hp', .arrow hp => absurd hp hp'
    | _, _, _, _, .arrow_maybe _ _, .arrow_maybe _ _ => rfl
    | _, _, _, _, .cast h₁ h₂, .cast h₁' h₂' => by rw [Apply.det h₁ h₁', Res.det h₂ h₂']
    | _, _, _, _, .some_none _, .some_none _ => rfl
    | _, _, _, _, .some_none hn, .some hn' _ => absurd hn hn'
    | _, _, _, _, .some hn' _, .some_none hn => absurd hn hn'
    | _, _, _, _, .some _ h, .some _ h' => by rw [Res.det h h']
    | _, _, _, _, .other h, .some_none _ => by simp [Val.isFun] at h
    | _, _, _, _, .other h, .some _ _ => by simp [Val.isFun] at h
    | _, _, _, _, .some_none _, .other h => by simp [Val.isFun] at h
    | _, _, _, _, .some _ _, .other h => by simp [Val.isFun] at h
    | _, _, _, _, .other _, .other _ => rfl
    | _, _, _, _, .other h, .clo_none _ => by simp [Val.isFun] at h
    | _, _, _, _, .other h, .clo _ _ => by simp [Val.isFun] at h
    | _, _, _, _, .other h, .clo_maybe _ _ _ => by simp [Val.isFun] at h
    | _, _, _, _, .other h, .arrow_none _ => by simp [Val.isFun] at h
    | _, _, _, _, .other h, .arrow _ => by simp [Val.isFun] at h
    | _, _, _, _, .other h, .arrow_maybe _ _ => by simp [Val.isFun] at h
    | _, _, _, _, .other h, .cast _ _ => by simp [Val.isFun] at h
    | _, _, _, _, .clo_none _, .other h => by simp [Val.isFun] at h
    | _, _, _, _, .clo _ _, .other h => by simp [Val.isFun] at h
    | _, _, _, _, .clo_maybe _ _ _, .other h => by simp [Val.isFun] at h
    | _, _, _, _, .arrow_none _, .other h => by simp [Val.isFun] at h
    | _, _, _, _, .arrow _, .other h => by simp [Val.isFun] at h
    | _, _, _, _, .arrow_maybe _ _, .other h => by simp [Val.isFun] at h
    | _, _, _, _, .cast _ _, .other h => by simp [Val.isFun] at h
  termination_by structural h
  theorem Res.det {t p s s' : Val D} (h : Res t p s) (h' : Res t p s') : s = s' :=
    match t, p, s, s', h, h' with
    | _, _, _, _, .arrow, .arrow => rfl
    | _, _, _, _, .arrow, .other ht _ => by simp [Val.isArrow] at ht
    | _, _, _, _, .other ht _, .arrow => by simp [Val.isArrow] at ht
    | _, _, _, _, .other _ h, .other _ h' => Run.det h h'
  termination_by structural h
end

/-- Every term, in every environment, has exactly one result [27.2]. -/
theorem one_result (e : Term D) (ρ : Val D) : ∃ r, Eval e ρ r ∧ ∀ r', Eval e ρ r' → r' = r := by
  obtain ⟨r, hr⟩ := terminates e ρ
  exact ⟨r, hr, fun r' hr' => Eval.det hr' hr⟩

end Nagelfluh.Evaluator
