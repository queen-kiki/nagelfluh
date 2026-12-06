import Core.EvaluatorEnds

/-!
# A check without a drop means a run without a drop

A check is a run of the same program in which some inputs are not known exactly: an input of
type `T` is replaced by `data T false`, "some value within `T`". This file proves that such a
run tells the truth about every run it stands for.

`Below v V` reads "`V` bounds `v`": `V` is what a check knows about a value that is really `v`.

- Data is bounded by bigger data; by data marked known, only by itself.
- Pairs, boxes, alternatives and functions are bounded part by part. A closure is bounded by
  the same body in a bounding environment.
- A value is bounded by `maybe V` when it is nothing or `V` bounds it.

Then, for environments `ρ` and `Γ` with `Below ρ Γ`:

- `Eval.bounded`: the result in `Γ` bounds the result in `ρ`;
- `check_sound`: if the run in `Γ` drops nothing, the run in `ρ` drops nothing.

The reason is `lost_below`: a fit that loses something in the run loses something in the check,
because a check counts a fit as lost unless its type is known exactly.

SPEC section 28.
-/

namespace Nagelfluh.Evaluator

open Data

variable {D : Type} [Data D]

/-! ## Order -/

theorem le_bot_eq {a : D} (h : le a bot) : a = bot := Data.le_antisymm h (bot_le a)

theorem inf_mono {a a' b b' : D} (h₁ : le a a') (h₂ : le b b') : le (inf a b) (inf a' b') :=
  le_inf (Data.le_trans (inf_le_left a b) h₁) (Data.le_trans (inf_le_right a b) h₂)

theorem sup_mono {a a' b b' : D} (h₁ : le a a') (h₂ : le b b') : le (sup a b) (sup a' b') :=
  sup_le (Data.le_trans h₁ (le_sup_left a' b')) (Data.le_trans h₂ (le_sup_right a' b'))

theorem bot_inf (a : D) : inf bot a = bot := le_bot_eq (inf_le_left bot a)

theorem bot_sup_bot : sup (bot : D) bot = bot :=
  le_bot_eq (sup_le (Data.le_refl _) (Data.le_refl _))

/-! ## Bounds -/

/-- `Below v V`: `V` bounds `v` [28.1]. -/
inductive Below : Val D → Val D → Prop
  | data {a A : D} {ka kA : Bool} : le a A → (kA = true → a = A ∧ ka = true) →
      Below (.data a ka) (.data A kA)
  | pair {a b A B : Val D} : Below a A → Below b B → Below (.pair a b) (.pair A B)
  | box {a A : Val D} : Below a A → Below (.box a) (.box A)
  | alt {a b A B : Val D} : Below a A → Below b B → Below (.alt a b) (.alt A B)
  | maybe {a A : Val D} : Below a A → Below (.maybe a) (.maybe A)
  | clo {d d' : Val D} {e : Term D} {ρ ρ' : Val D} : Below d d' → Below ρ ρ' →
      Below (.clo d e ρ) (.clo d' e ρ')
  | cast {g G t T : Val D} : Below g G → Below t T → T.isFun = true →
      Below (.cast g t) (.cast G T)
  | arrow {a b A B : Val D} : Below a A → Below b B → Below (.arrow a b) (.arrow A B)
  /-- Nothing is bounded by anything that may be nothing. -/
  | maybe_none {v A : Val D} : v.absent → Below v (.maybe A)
  | maybe_some {v A : Val D} : Below v A → Below v (.maybe A)

theorem absent_nothing : (Val.nothing : Val D).absent := rfl

theorem below_nothing : Below (Val.nothing : Val D) .nothing :=
  Below.data (Data.le_refl _) (fun _ => ⟨rfl, rfl⟩)

/-- A value within a type is bounded by "some value within that type" [28.2]. -/
theorem below_type {d T : D} (h : le d T) (k : Bool) : Below (.data d k) (.data T false) :=
  Below.data h (fun hk => Bool.noConfusion hk)

/-- What is known exactly bounds only itself. -/
theorem Below.eq_of_known {v V : Val D} (h : Below v V) : V.known = true → v = V := by
  induction h with
  | @data a A ka kA h₁ h₂ =>
    intro hk
    have hk' : kA = true := hk
    obtain ⟨e₁, e₂⟩ := h₂ hk'
    rw [e₁, e₂, hk']
  | pair _ _ iha ihb =>
    intro hk; simp [Val.known] at hk; rw [iha hk.1, ihb hk.2]
  | box _ ih => intro hk; rw [ih hk]
  | alt _ _ iha ihb =>
    intro hk; simp [Val.known] at hk; rw [iha hk.1, ihb hk.2]
  | maybe _ _ => intro hk; simp [Val.known] at hk
  | clo _ _ ihd ihρ =>
    intro hk; simp [Val.known] at hk; rw [ihd hk.1, ihρ hk.2]
  | cast _ _ _ ihg iht =>
    intro hk; simp [Val.known] at hk; rw [ihg hk.1, iht hk.2]
  | arrow _ _ iha ihb =>
    intro hk; simp [Val.known] at hk; rw [iha hk.1, ihb hk.2]
  | maybe_none _ => intro hk; simp [Val.known] at hk
  | maybe_some _ _ => intro hk; simp [Val.known] at hk

/-- What is bounded by nothing is nothing. -/
theorem Below.absent {v V : Val D} (h : Below v V) : V.absent → v.absent := by
  induction h with
  | @data a A ka kA h₁ h₂ =>
    intro (hA : A = bot)
    exact le_bot_eq (hA ▸ h₁)
  | pair _ _ _ _ => exact fun h => h
  | box _ _ => exact fun h => h
  | alt _ _ iha ihb => exact fun h => ⟨iha h.1, ihb h.2⟩
  | maybe _ ih => exact ih
  | clo _ _ _ _ => exact fun h => h
  | cast _ _ _ _ _ => exact fun h => h
  | arrow _ _ _ _ => exact fun h => h
  | maybe_none hv => exact fun _ => hv
  | maybe_some _ ih => exact ih

/-- What is bounded by something certain is certain. -/
theorem Below.present {v V : Val D} (h : Below v V) : V.present → v.present := by
  induction h with
  | @data a A ka kA h₁ h₂ =>
    rintro ⟨hk, hne⟩
    obtain ⟨e₁, e₂⟩ := h₂ hk
    exact ⟨e₂, e₁ ▸ hne⟩
  | pair _ _ _ _ => exact fun h => h
  | box _ _ => exact fun h => h
  | alt _ _ iha ihb => exact Or.imp iha ihb
  | maybe _ _ => exact fun h => h.elim
  | clo _ _ _ _ => exact fun h => h
  | cast _ _ _ _ _ => exact fun h => h
  | arrow _ _ _ _ => exact fun h => h
  | maybe_none _ => exact fun h => h.elim
  | maybe_some _ _ => exact fun h => h.elim

theorem absent_dpart : ∀ {v : Val D}, v.absent → v.dpart = bot
  | .data _ _, h => h
  | .alt a b, h => by
    show sup a.dpart b.dpart = bot
    rw [absent_dpart h.1, absent_dpart h.2, bot_sup_bot]
  | .maybe a, h => absent_dpart (v := a) h
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim

/-- The data in a bounded value is within the data in its bound. -/
theorem Below.dpart {v V : Val D} (h : Below v V) :
    le v.dpart V.dpart ∧ (V.dknown = true → v.dpart = V.dpart ∧ v.dknown = true) := by
  induction h with
  | data h₁ h₂ => exact ⟨h₁, h₂⟩
  | pair _ _ _ _ => exact ⟨Data.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
  | box _ _ => exact ⟨Data.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
  | alt _ _ iha ihb =>
    refine ⟨sup_mono iha.1 ihb.1, fun hk => ?_⟩
    simp [Val.dknown] at hk
    obtain ⟨e₁, k₁⟩ := iha.2 hk.1
    obtain ⟨e₂, k₂⟩ := ihb.2 hk.2
    simp [Val.dpart, Val.dknown, e₁, e₂, k₁, k₂]
  | maybe _ ih => exact ⟨ih.1, fun hk => by simp [Val.dknown] at hk⟩
  | clo _ _ _ _ => exact ⟨Data.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
  | cast _ _ _ _ _ => exact ⟨Data.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
  | arrow _ _ _ _ => exact ⟨Data.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
  | maybe_none hv =>
    exact ⟨by rw [absent_dpart hv]; exact bot_le _, fun hk => by simp [Val.dknown] at hk⟩
  | maybe_some _ ih => exact ⟨ih.1, fun hk => by simp [Val.dknown] at hk⟩

theorem Below.isFun {f F : Val D} (h : Below f F) : F.isFun = true → f.isFun = true := by
  cases h <;> first | exact fun h => h | (intro hf; simp [Val.isFun] at hf)

/-! ## Or nothing -/

theorem opt_opt (v : Val D) : opt (opt v) = opt v := by cases v <;> rfl

theorem absent_opt (v : Val D) : (opt v).absent ↔ v.absent := by cases v <;> exact Iff.rfl

theorem below_absent_opt {v : Val D} (hv : v.absent) (V : Val D) : Below v (opt V) := by
  cases V <;> exact Below.maybe_none hv

theorem below_opt {v V : Val D} (h : Below v V) : Below v (opt V) := by
  cases V <;> first | exact h | exact Below.maybe_some h

theorem below_opt_opt {v V : Val D} (h : Below v V) : Below (opt v) (opt V) := by
  cases h with
  | data h₁ h₂ => exact Below.maybe (Below.data h₁ h₂)
  | pair ha hb => exact Below.maybe (Below.pair ha hb)
  | box ha => exact Below.maybe (Below.box ha)
  | alt ha hb => exact Below.maybe (Below.alt ha hb)
  | maybe ha => exact Below.maybe ha
  | clo hd hρ => exact Below.maybe (Below.clo hd hρ)
  | cast hg ht hT => exact Below.maybe (Below.cast hg ht hT)
  | arrow ha hb => exact Below.maybe (Below.arrow ha hb)
  | maybe_none hv => exact Below.maybe_none ((absent_opt _).mpr hv)
  | @maybe_some v A ha =>
    cases v with
    | maybe a => exact Below.maybe_some ha
    | data d k => exact Below.maybe ha
    | pair a b => exact Below.maybe ha
    | box a => exact Below.maybe ha
    | alt a b => exact Below.maybe ha
    | clo d e ρ => exact Below.maybe ha
    | cast g t => exact Below.maybe ha
    | arrow a b => exact Below.maybe ha

/-! ## Nothing stays nothing -/

theorem absent_fst : ∀ {v : Val D}, v.absent → v.fst.absent
  | .data _ _, _ => rfl
  | .alt _ _, h => ⟨absent_fst h.1, absent_fst h.2⟩
  | .maybe _, h => (absent_opt _).mpr (absent_fst h)
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim

theorem absent_snd : ∀ {v : Val D}, v.absent → v.snd.absent
  | .data _ _, _ => rfl
  | .alt _ _, h => ⟨absent_snd h.1, absent_snd h.2⟩
  | .maybe _, h => (absent_opt _).mpr (absent_snd h)
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim

theorem absent_unbox : ∀ {v : Val D}, v.absent → v.unbox.absent
  | .data _ _, _ => rfl
  | .alt _ _, h => ⟨absent_unbox h.1, absent_unbox h.2⟩
  | .maybe _, h => (absent_opt _).mpr (absent_unbox h)
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim

theorem absent_dom : ∀ {v : Val D}, v.absent → v.dom.absent
  | .data _ _, _ => rfl
  | .alt _ _, h => ⟨absent_dom h.1, absent_dom h.2⟩
  | .maybe a, h => absent_dom (v := a) h
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim

theorem absent_lookup : ∀ {v : Val D} (i : Nat), v.absent → (lookup v i).absent
  | .data _ _, _, _ => rfl
  | .alt _ _, _, _ => rfl
  | .maybe _, i, h => (absent_opt _).mpr (absent_lookup i h)
  | .pair _ _, _, h => h.elim
  | .box _, _, h => h.elim
  | .clo _ _ _, _, h => h.elim
  | .cast _ _, _, h => h.elim
  | .arrow _ _, _, h => h.elim

theorem absent_fitPair (fa fb : Val D → Val D) : ∀ {t : Val D}, t.absent →
    (fitPair t fa fb).absent
  | .data _ _, _ => rfl
  | .alt _ _, h => ⟨absent_fitPair fa fb h.1, absent_fitPair fa fb h.2⟩
  | .maybe _, h => (absent_opt _).mpr (absent_fitPair fa fb h)
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim

theorem absent_fitBox (fa : Val D → Val D) : ∀ {t : Val D}, t.absent → (fitBox t fa).absent
  | .data _ _, _ => rfl
  | .alt _ _, h => ⟨absent_fitBox fa h.1, absent_fitBox fa h.2⟩
  | .maybe _, h => (absent_opt _).mpr (absent_fitBox fa h)
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim

theorem absent_fitFn (g : Val D) : ∀ {t : Val D}, t.absent → (fitFn g t).absent
  | .data _ _, _ => rfl
  | .alt _ _, h => ⟨absent_fitFn g h.1, absent_fitFn g h.2⟩
  | .maybe _, h => (absent_opt _).mpr (absent_fitFn g h)
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim

/-- Nothing fitted is nothing. -/
theorem absent_fit (t : Val D) : ∀ {v : Val D}, v.absent → (fit t v).absent
  | .data d k, h => by
    have hd : d = bot := h
    show inf d t.dpart = bot
    rw [hd, bot_inf]
  | .alt _ _, h => ⟨absent_fit t h.1, absent_fit t h.2⟩
  | .maybe _, h => (absent_opt _).mpr (absent_fit t h)
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim

/-! ## The parts of the rules keep bounds -/

theorem fst_below {v V : Val D} (h : Below v V) : Below v.fst V.fst := by
  induction h with
  | data h₁ h₂ => exact Below.data (Data.le_refl _) (fun hk => ⟨rfl, (h₂ hk).2⟩)
  | pair ha _ _ _ => exact ha
  | box _ _ => exact below_nothing
  | alt _ _ iha ihb => exact Below.alt iha ihb
  | maybe _ ih => exact below_opt_opt ih
  | clo _ _ _ _ => exact below_nothing
  | cast _ _ _ _ _ => exact below_nothing
  | arrow _ _ _ _ => exact below_nothing
  | maybe_none hv => exact below_absent_opt (absent_fst hv) _
  | maybe_some _ ih => exact below_opt ih

theorem snd_below {v V : Val D} (h : Below v V) : Below v.snd V.snd := by
  induction h with
  | data h₁ h₂ => exact Below.data (Data.le_refl _) (fun hk => ⟨rfl, (h₂ hk).2⟩)
  | pair _ hb _ _ => exact hb
  | box _ _ => exact below_nothing
  | alt _ _ iha ihb => exact Below.alt iha ihb
  | maybe _ ih => exact below_opt_opt ih
  | clo _ _ _ _ => exact below_nothing
  | cast _ _ _ _ _ => exact below_nothing
  | arrow _ _ _ _ => exact below_nothing
  | maybe_none hv => exact below_absent_opt (absent_snd hv) _
  | maybe_some _ ih => exact below_opt ih

theorem unbox_below {v V : Val D} (h : Below v V) : Below v.unbox V.unbox := by
  induction h with
  | data h₁ h₂ => exact Below.data (Data.le_refl _) (fun hk => ⟨rfl, (h₂ hk).2⟩)
  | pair _ _ _ _ => exact below_nothing
  | box ha _ => exact ha
  | alt _ _ iha ihb => exact Below.alt iha ihb
  | maybe _ ih => exact below_opt_opt ih
  | clo _ _ _ _ => exact below_nothing
  | cast _ _ _ _ _ => exact below_nothing
  | arrow _ _ _ _ => exact below_nothing
  | maybe_none hv => exact below_absent_opt (absent_unbox hv) _
  | maybe_some _ ih => exact below_opt ih

/-- What bounds a value that is something bounds it as what it is when it is something. -/
theorem below_sure {v V : Val D} (h : Below v V) : ¬ v.absent → Below v.sure V.sure := by
  induction h with
  | data h₁ h₂ => exact fun _ => Below.data h₁ h₂
  | pair ha hb _ _ => exact fun _ => Below.pair ha hb
  | box ha _ => exact fun _ => Below.box ha
  | alt ha hb _ _ => exact fun _ => Below.alt ha hb
  | maybe _ ih => exact fun hn => ih hn
  | clo hd hρ _ _ => exact fun _ => Below.clo hd hρ
  | cast hg ht hT _ _ => exact fun _ => Below.cast hg ht hT
  | arrow ha hb _ _ => exact fun _ => Below.arrow ha hb
  | maybe_none hv => exact fun hn => (hn hv).elim
  | maybe_some _ ih => exact fun hn => ih hn

theorem dom_below {f F : Val D} (h : Below f F) : Below f.dom F.dom := by
  induction h with
  | data _ _ => exact below_nothing
  | pair _ _ _ _ => exact below_nothing
  | box _ _ => exact below_nothing
  | alt _ _ iha ihb => exact Below.alt iha ihb
  | maybe _ ih => exact Below.maybe ih
  | clo hd _ _ _ => exact hd
  | cast _ _ _ _ iht => exact iht
  | arrow ha _ _ _ => exact ha
  | maybe_none hv => exact Below.maybe_none (absent_dom hv)
  | maybe_some _ ih => exact Below.maybe_some ih

theorem lookup_below {ρ Γ : Val D} (h : Below ρ Γ) : ∀ i, Below (lookup ρ i) (lookup Γ i) := by
  induction h with
  | pair hx _ _ ihρ =>
    intro i
    cases i with
    | zero => exact hx
    | succ i => exact ihρ i
  | data _ _ => exact fun _ => below_nothing
  | box _ _ => exact fun _ => below_nothing
  | alt _ _ _ _ => exact fun _ => below_nothing
  | maybe _ ih => exact fun i => below_opt_opt (ih i)
  | clo _ _ _ _ => exact fun _ => below_nothing
  | cast _ _ _ _ _ => exact fun _ => below_nothing
  | arrow _ _ _ _ => exact fun _ => below_nothing
  | maybe_none hv => exact fun i => below_absent_opt (absent_lookup i hv) _
  | maybe_some _ ih => exact fun i => below_opt (ih i)

theorem primV_below (o : Op D) {x X y Y : Val D} (hx : Below x X) (hy : Below y Y) :
    Below (primV o x y) (primV o X Y) := by
  obtain ⟨hx₁, hx₂⟩ := hx.dpart
  obtain ⟨hy₁, hy₂⟩ := hy.dpart
  refine Below.data (o.mono hx₁ hy₁) (fun hk => ?_)
  simp at hk
  obtain ⟨e₁, k₁⟩ := hx₂ hk.1
  obtain ⟨e₂, k₂⟩ := hy₂ hk.2
  simp [e₁, e₂, k₁, k₂]

/-- A strict pair is bounded by the strict pair of what bounds its sides: where the check has
nothing the run has nothing, where the check is sure the run is, and else the check says "or
nothing". -/
theorem mkPair_below {x y X Y : Val D} (hx : Below x X) (hy : Below y Y) :
    Below (mkPair x y) (mkPair X Y) := by
  rcases Classical.em (X.absent ∨ Y.absent) with hN | hN
  · rw [mkPair_none hN, mkPair_none (hN.imp hx.absent hy.absent)]
    exact below_nothing
  · rcases Classical.em (X.present ∧ Y.present) with hP | hP
    · rw [mkPair_some hP.1 hP.2, mkPair_some (hx.present hP.1) (hy.present hP.2)]
      exact Below.pair hx hy
    · rw [mkPair_maybe hN hP]
      exact mkPair_cases x y (fun v => Below v (.maybe (.pair X Y)))
        (Below.maybe_none absent_nothing) (Below.maybe_some (Below.pair hx hy))
        (Below.maybe (Below.pair hx hy))

theorem mkBox_below {x X : Val D} (hx : Below x X) : Below (mkBox x) (mkBox X) := by
  rcases Classical.em X.absent with hN | hN
  · rw [mkBox_none hN, mkBox_none (hx.absent hN)]
    exact below_nothing
  · rcases Classical.em X.present with hP | hP
    · rw [mkBox_some hP, mkBox_some (hx.present hP)]
      exact Below.box hx
    · rw [mkBox_maybe hN hP]
      exact mkBox_cases x (fun v => Below v (.maybe (.box X)))
        (Below.maybe_none absent_nothing) (Below.maybe_some (Below.box hx))
        (Below.maybe (Below.box hx))

theorem fitPair_below {t T : Val D} (h : Below t T) {fa fb fA fB : Val D → Val D}
    (ha : ∀ {s S : Val D}, Below s S → Below (fa s) (fA S))
    (hb : ∀ {s S : Val D}, Below s S → Below (fb s) (fB S)) :
    Below (fitPair t fa fb) (fitPair T fA fB) := by
  induction h with
  | data _ _ => exact below_nothing
  | pair h₁ h₂ _ _ => exact mkPair_below (ha h₁) (hb h₂)
  | box _ _ => exact below_nothing
  | alt _ _ ih₁ ih₂ => exact Below.alt ih₁ ih₂
  | maybe _ ih => exact below_opt_opt ih
  | clo _ _ _ _ => exact below_nothing
  | cast _ _ _ _ _ => exact below_nothing
  | arrow _ _ _ _ => exact below_nothing
  | maybe_none hv => exact below_absent_opt (absent_fitPair fa fb hv) _
  | maybe_some _ ih => exact below_opt ih

theorem fitBox_below {t T : Val D} (h : Below t T) {fa fA : Val D → Val D}
    (ha : ∀ {s S : Val D}, Below s S → Below (fa s) (fA S)) :
    Below (fitBox t fa) (fitBox T fA) := by
  induction h with
  | data _ _ => exact below_nothing
  | pair _ _ _ _ => exact below_nothing
  | box h₁ _ => exact mkBox_below (ha h₁)
  | alt _ _ ih₁ ih₂ => exact Below.alt ih₁ ih₂
  | maybe _ ih => exact below_opt_opt ih
  | clo _ _ _ _ => exact below_nothing
  | cast _ _ _ _ _ => exact below_nothing
  | arrow _ _ _ _ => exact below_nothing
  | maybe_none hv => exact below_absent_opt (absent_fitBox fa hv) _
  | maybe_some _ ih => exact below_opt ih

theorem fitFn_below {g G : Val D} (hg : Below g G) {t T : Val D} (h : Below t T) :
    Below (fitFn g t) (fitFn G T) := by
  induction h with
  | data _ _ => exact below_nothing
  | pair _ _ _ _ => exact below_nothing
  | box _ _ => exact below_nothing
  | alt _ _ ih₁ ih₂ => exact Below.alt ih₁ ih₂
  | maybe _ ih => exact below_opt_opt ih
  | clo hd hρ _ _ => exact Below.cast hg (Below.clo hd hρ) rfl
  | cast hg' ht hT _ _ => exact Below.cast hg (Below.cast hg' ht hT) rfl
  | arrow ha hb _ _ => exact Below.cast hg (Below.arrow ha hb) rfl
  | maybe_none hv => exact below_absent_opt (absent_fitFn g hv) _
  | maybe_some _ ih => exact below_opt ih

/-- Fitting keeps bounds: a bounded value fitted at a bounded type is bounded by the fit of the
bounds. -/
theorem fit_below {v V : Val D} (h : Below v V) :
    ∀ {t T : Val D}, Below t T → Below (fit t v) (fit T V) := by
  induction h with
  | data h₁ h₂ =>
    intro t T ht
    obtain ⟨hd, hk⟩ := ht.dpart
    refine Below.data (inf_mono h₁ hd) (fun hkk => ?_)
    simp at hkk
    obtain ⟨e₁, e₂⟩ := h₂ hkk.1
    obtain ⟨e₃, e₄⟩ := hk hkk.2
    simp [e₁, e₂, e₃, e₄]
  | pair _ _ iha ihb =>
    intro t T ht; exact fitPair_below ht (fun hs => iha hs) (fun hs => ihb hs)
  | box _ ih => intro t T ht; exact fitBox_below ht (fun hs => ih hs)
  | alt _ _ iha ihb => intro t T ht; exact Below.alt (iha ht) (ihb ht)
  | maybe _ ih => intro t T ht; exact below_opt_opt (ih ht)
  | clo hd hρ _ _ => intro t T ht; exact fitFn_below (Below.clo hd hρ) ht
  | cast hg ht' hT _ _ => intro t T ht; exact fitFn_below (Below.cast hg ht' hT) ht
  | arrow ha hb _ _ => intro t T ht; exact fitFn_below (Below.arrow ha hb) ht
  | maybe_none hv => intro t T ht; exact below_absent_opt (absent_fit t hv) _
  | maybe_some _ ih => intro t T ht; exact below_opt (ih ht)

/-! ## What is lost in a run is lost in the check -/

theorem miss_absent : ∀ {v t : Val D}, miss t v → ¬ v.absent
  | .data d _, t, h, hv => by
    have hd : d = bot := hv
    exact h (hd ▸ bot_le _)
  | .alt _ _, _, h, hv => h.elim (fun h => miss_absent h hv.1) (fun h => miss_absent h hv.2)
  | .maybe a, _, h, hv => miss_absent (v := a) h hv
  | .pair _ _, _, _, hv => hv
  | .box _, _, _, hv => hv
  | .clo _ _ _, _, _, hv => hv
  | .cast _ _, _, _, hv => hv
  | .arrow _ _, _, _, hv => hv

theorem lost_not_absent {t v : Val D} (h : Lost t v) : ¬ v.absent :=
  h.elim miss_absent (fun h => h.1)

theorem missPair_mono {la lb la' lb' : Val D → Prop} (ha : ∀ s, la s → la' s)
    (hb : ∀ s, lb s → lb' s) : ∀ t : Val D, missPair t la lb → missPair t la' lb'
  | .pair s t => Or.imp (ha s) (hb t)
  | .alt s t => And.imp (missPair_mono ha hb s) (missPair_mono ha hb t)
  | .data _ _ => id
  | .box _ => id
  | .maybe _ => id
  | .clo _ _ _ => id
  | .cast _ _ => id
  | .arrow _ _ => id

theorem missBox_mono {la la' : Val D → Prop} (ha : ∀ s, la s → la' s) :
    ∀ t : Val D, missBox t la → missBox t la'
  | .box s => ha s
  | .alt s t => And.imp (missBox_mono ha s) (missBox_mono ha t)
  | .data _ _ => id
  | .pair _ _ => id
  | .maybe _ => id
  | .clo _ _ _ => id
  | .cast _ _ => id
  | .arrow _ _ => id

/-- What a type misses of a value, it misses of every bound of that value. -/
theorem miss_mono {v V : Val D} (h : Below v V) : ∀ t : Val D, miss t v → miss t V := by
  induction h with
  | data h₁ _ => exact fun t hm hle => hm (Data.le_trans h₁ hle)
  | pair _ _ iha ihb => exact fun t => missPair_mono (fun s => iha s) (fun s => ihb s) t
  | box _ ih => exact fun t => missBox_mono (fun s => ih s) t
  | alt _ _ iha ihb => exact fun t => Or.imp (iha t) (ihb t)
  | maybe _ ih => exact ih
  | clo _ _ _ _ => exact fun _ h => h
  | cast _ _ _ _ _ => exact fun _ h => h
  | arrow _ _ _ _ => exact fun _ h => h
  | maybe_none hv => exact fun t hm => absurd hv (miss_absent hm)
  | maybe_some _ ih => exact ih

/-- A fit that loses something in the run loses something in the check [28.4]. -/
theorem lost_below {t T v V : Val D} (ht : Below t T) (hv : Below v V) (h : Lost t v) :
    Lost T V := by
  cases hk : T.known with
  | false => exact Or.inr ⟨fun hV => lost_not_absent h (hv.absent hV), hk⟩
  | true =>
    have e := ht.eq_of_known hk
    subst e
    rcases h with h | ⟨_, h⟩
    · exact Or.inl (miss_mono hv _ h)
    · rw [hk] at h; exact Bool.noConfusion h

theorem absent_not_lostPair : ∀ {v : Val D}, v.absent → ¬ v.lostPair
  | .data _ _, h, hl => hl h
  | .alt _ _, h, hl =>
    hl.elim (absent_not_lostPair h.1) (absent_not_lostPair h.2)
  | .maybe a, h, hl => absent_not_lostPair (v := a) h hl
  | .pair _ _, h, _ => h
  | .box _, h, _ => h
  | .clo _ _ _, h, _ => h
  | .cast _ _, h, _ => h
  | .arrow _ _, h, _ => h

theorem absent_not_lostBox : ∀ {v : Val D}, v.absent → ¬ v.lostBox
  | .data _ _, h, hl => hl h
  | .alt _ _, h, hl =>
    hl.elim (absent_not_lostBox h.1) (absent_not_lostBox h.2)
  | .maybe a, h, hl => absent_not_lostBox (v := a) h hl
  | .pair _ _, h, _ => h
  | .box _, h, _ => h
  | .clo _ _ _, h, _ => h
  | .cast _ _, h, _ => h
  | .arrow _ _, h, _ => h

theorem absent_not_lostData : ∀ {v : Val D}, v.absent → ¬ v.lostData
  | .data _ _, _, hl => hl
  | .alt _ _, h, hl =>
    hl.elim (absent_not_lostData h.1) (absent_not_lostData h.2)
  | .maybe a, h, hl => absent_not_lostData (v := a) h hl
  | .pair _ _, h, _ => h
  | .box _, h, _ => h
  | .clo _ _ _, h, _ => h
  | .cast _ _, h, _ => h
  | .arrow _ _, h, _ => h

theorem absent_not_lostFun : ∀ {v : Val D}, v.absent → ¬ v.lostFun
  | .data _ _, h, hl => hl h
  | .alt _ _, h, hl =>
    hl.elim (absent_not_lostFun h.1) (absent_not_lostFun h.2)
  | .maybe a, h, hl => absent_not_lostFun (v := a) h hl
  | .pair _ _, h, _ => h
  | .box _, h, _ => h
  | .clo _ _ _, h, _ => h
  | .cast _ _, h, _ => h
  | .arrow _ _, h, _ => h

theorem lostPair_below {v V : Val D} (h : Below v V) : v.lostPair → V.lostPair := by
  induction h with
  | @data a A ka kA h₁ _ => exact fun hne (hA : A = bot) => hne (le_bot_eq (hA ▸ h₁))
  | pair _ _ _ _ => exact fun h => h
  | box _ _ => exact fun h => h
  | alt _ _ iha ihb => exact Or.imp iha ihb
  | maybe _ ih => exact ih
  | clo _ _ _ _ => exact fun h => h
  | cast _ _ _ _ _ => exact fun h => h
  | arrow _ _ _ _ => exact fun h => h
  | maybe_none hv => exact fun hl => absurd hl (absent_not_lostPair hv)
  | maybe_some _ ih => exact ih

theorem lostBox_below {v V : Val D} (h : Below v V) : v.lostBox → V.lostBox := by
  induction h with
  | @data a A ka kA h₁ _ => exact fun hne (hA : A = bot) => hne (le_bot_eq (hA ▸ h₁))
  | pair _ _ _ _ => exact fun h => h
  | box _ _ => exact fun h => h
  | alt _ _ iha ihb => exact Or.imp iha ihb
  | maybe _ ih => exact ih
  | clo _ _ _ _ => exact fun h => h
  | cast _ _ _ _ _ => exact fun h => h
  | arrow _ _ _ _ => exact fun h => h
  | maybe_none hv => exact fun hl => absurd hl (absent_not_lostBox hv)
  | maybe_some _ ih => exact ih

theorem lostData_below {v V : Val D} (h : Below v V) : v.lostData → V.lostData := by
  induction h with
  | data _ _ => exact fun h => h
  | pair _ _ _ _ => exact fun h => h
  | box _ _ => exact fun h => h
  | alt _ _ iha ihb => exact Or.imp iha ihb
  | maybe _ ih => exact ih
  | clo _ _ _ _ => exact fun h => h
  | cast _ _ _ _ _ => exact fun h => h
  | arrow _ _ _ _ => exact fun h => h
  | maybe_none hv => exact fun hl => absurd hl (absent_not_lostData hv)
  | maybe_some _ ih => exact ih

theorem lostFun_below {v V : Val D} (h : Below v V) : v.lostFun → V.lostFun := by
  induction h with
  | @data a A ka kA h₁ _ => exact fun hne (hA : A = bot) => hne (le_bot_eq (hA ▸ h₁))
  | pair _ _ _ _ => exact fun h => h
  | box _ _ => exact fun h => h
  | alt _ _ iha ihb => exact Or.imp iha ihb
  | maybe _ ih => exact ih
  | clo _ _ _ _ => exact fun h => h
  | cast _ _ _ _ _ => exact fun h => h
  | arrow _ _ _ _ => exact fun h => h
  | maybe_none hv => exact fun hl => absurd hl (absent_not_lostFun hv)
  | maybe_some _ ih => exact ih

/-! ## Under some number of "or nothing" -/

/-- `Wraps F F₀`: `F` is `F₀`, or `F₀` or nothing, or that or nothing, and so on. -/
inductive Wraps : Val D → Val D → Prop
  | here (F : Val D) : Wraps F F
  | maybe {F F₀ : Val D} : Wraps F F₀ → Wraps (.maybe F) F₀

theorem absent_not_fun {v : Val D} (hv : v.absent) (hf : v.isFun = true) : False := by
  cases v <;> first | exact hv | simp [Val.isFun] at hf

/-- A bound of a function is a function, or that or nothing. -/
theorem below_fun {f F : Val D} (h : Below f F) : f.isFun = true →
    ∃ F₀, F₀.isFun = true ∧ Below f F₀ ∧ Wraps F F₀ := by
  induction h with
  | data _ _ => intro hf; simp [Val.isFun] at hf
  | pair _ _ _ _ => intro hf; simp [Val.isFun] at hf
  | box _ _ => intro hf; simp [Val.isFun] at hf
  | alt _ _ _ _ => intro hf; simp [Val.isFun] at hf
  | maybe _ _ => intro hf; simp [Val.isFun] at hf
  | clo hd hρ _ _ => exact fun _ => ⟨_, rfl, Below.clo hd hρ, Wraps.here _⟩
  | cast hg ht hT _ _ => exact fun _ => ⟨_, rfl, Below.cast hg ht hT, Wraps.here _⟩
  | arrow ha hb _ _ => exact fun _ => ⟨_, rfl, Below.arrow ha hb, Wraps.here _⟩
  | maybe_none hv => exact fun hf => (absent_not_fun hv hf).elim
  | maybe_some _ ih =>
    intro hf
    obtain ⟨F₀, h₁, h₂, h₃⟩ := ih hf
    exact ⟨F₀, h₁, h₂, Wraps.maybe h₃⟩

theorem below_alt_inv {u v : Val D} : ∀ {F : Val D}, Below (.alt u v) F →
    ((Val.alt u v).absent ∧ ∃ A, F = .maybe A) ∨
      ∃ U V, Below u U ∧ Below v V ∧ Wraps F (.alt U V)
  | _, .alt ha hb => Or.inr ⟨_, _, ha, hb, Wraps.here _⟩
  | _, .maybe_none hv => Or.inl ⟨hv, _, rfl⟩
  | _, .maybe_some h =>
    match below_alt_inv h with
    | Or.inl ⟨hv, _⟩ => Or.inl ⟨hv, _, rfl⟩
    | Or.inr ⟨U, V, ha, hb, hw⟩ => Or.inr ⟨U, V, ha, hb, Wraps.maybe hw⟩

theorem below_maybe_inv {u : Val D} : ∀ {F : Val D}, Below (.maybe u) F →
    ((Val.maybe u).absent ∧ ∃ A, F = .maybe A) ∨ ∃ U, Below u U ∧ Wraps F (.maybe U)
  | _, .maybe ha => Or.inr ⟨_, ha, Wraps.here _⟩
  | _, .maybe_none hv => Or.inl ⟨hv, _, rfl⟩
  | _, .maybe_some h =>
    match below_maybe_inv h with
    | Or.inl ⟨hv, _⟩ => Or.inl ⟨hv, _, rfl⟩
    | Or.inr ⟨U, ha, hw⟩ => Or.inr ⟨U, ha, Wraps.maybe hw⟩

theorem below_data_inv {d : D} {k : Bool} : ∀ {F : Val D}, Below (.data d k) F →
    ((Val.data d k).absent ∧ ∃ A, F = .maybe A) ∨
      ∃ B kB, (kB = true → k = true) ∧ Wraps F (.data B kB)
  | _, .data _ h₂ => Or.inr ⟨_, _, fun hk => (h₂ hk).2, Wraps.here _⟩
  | _, .maybe_none hv => Or.inl ⟨hv, _, rfl⟩
  | _, .maybe_some h =>
    match below_data_inv h with
    | Or.inl ⟨hv, _⟩ => Or.inl ⟨hv, _, rfl⟩
    | Or.inr ⟨B, kB, hk, hw⟩ => Or.inr ⟨B, kB, hk, Wraps.maybe hw⟩

theorem below_pair_inv {u v : Val D} : ∀ {F : Val D}, Below (.pair u v) F →
    ∃ U V, Wraps F (.pair U V)
  | _, .pair _ _ => ⟨_, _, Wraps.here _⟩
  | _, .maybe_none hv => hv.elim
  | _, .maybe_some h =>
    match below_pair_inv h with
    | ⟨U, V, hw⟩ => ⟨U, V, Wraps.maybe hw⟩

theorem below_box_inv {u : Val D} : ∀ {F : Val D}, Below (.box u) F → ∃ U, Wraps F (.box U)
  | _, .box _ => ⟨_, Wraps.here _⟩
  | _, .maybe_none hv => hv.elim
  | _, .maybe_some h =>
    match below_box_inv h with
    | ⟨U, hw⟩ => ⟨U, Wraps.maybe hw⟩

/-- Applying a function that may be nothing: apply the function; the result may be nothing. -/
theorem apply_wraps {F F₀ A : Val D} (hw : Wraps F F₀) : ∀ {R : Val D}, Apply F A R →
    ∃ x, Apply F₀ A x ∧ (R = x ∨ R = opt x) := by
  induction hw with
  | here F => exact fun h => ⟨_, h, Or.inl rfl⟩
  | maybe _ ih =>
    intro R h
    cases h with
    | maybe h' =>
      obtain ⟨x, hx, hy⟩ := ih h'
      refine ⟨x, hx, Or.inr ?_⟩
      rcases hy with rfl | rfl
      · rfl
      · exact opt_opt _
    | fn hf _ => simp [Val.isFun] at hf

theorem apply_maybe_opt {F A R : Val D} (h : Apply (.maybe F) A R) : ∃ x, R = opt x := by
  cases h with
  | maybe _ => exact ⟨_, rfl⟩
  | fn hf _ => simp [Val.isFun] at hf

theorem below_of_wrap {r x R : Val D} (h : Below r x) (hR : R = x ∨ R = opt x) : Below r R := by
  rcases hR with rfl | rfl
  · exact h
  · exact below_opt h

/-- Nothing applied is nothing. -/
theorem apply_absent : ∀ (f : Val D) {a r : Val D}, f.absent → Apply f a r → r.absent
  | .data _ _, _, _, _, h => by
    cases h with
    | data => rfl
    | fn hf _ => simp [Val.isFun] at hf
  | .alt u v, _, _, hf, h => by
    cases h with
    | alt h₁ h₂ => exact ⟨apply_absent u hf.1 h₁, apply_absent v hf.2 h₂⟩
    | fn hfun _ => simp [Val.isFun] at hfun
  | .maybe u, _, _, hf, h => by
    cases h with
    | maybe h₁ => exact (absent_opt _).mpr (apply_absent u hf h₁)
    | fn hfun _ => simp [Val.isFun] at hfun
  | .pair _ _, _, _, hf, _ => hf.elim
  | .box _, _, _, hf, _ => hf.elim
  | .clo _ _ _, _, _, hf, _ => hf.elim
  | .cast _ _, _, _, hf, _ => hf.elim
  | .arrow _ _, _, _, hf, _ => hf.elim

theorem shiftV_below (k : Int) {v V : Val D} (h : Below v V) :
    Below (shiftV k v) (shiftV k V) := by
  induction h with
  | data h₁ h₂ =>
    exact Below.data (sh_mono k h₁) (fun hk => by
      obtain ⟨e₁, e₂⟩ := h₂ hk
      exact ⟨by rw [e₁], e₂⟩)
  | pair _ _ iha ihb => exact Below.pair iha ihb
  | box _ ih => exact Below.box ih
  | alt _ _ iha ihb => exact Below.alt iha ihb
  | maybe _ ih => exact Below.maybe ih
  | clo _ _ ihd ihρ => exact Below.clo ihd ihρ
  | cast _ _ hT ihg iht => exact Below.cast ihg iht (by rw [isFun_shiftV]; exact hT)
  | arrow _ _ iha ihb => exact Below.arrow iha ihb
  | maybe_none hv => exact Below.maybe_none ((absent_shiftV k _).mpr hv)
  | maybe_some _ ih => exact Below.maybe_some ih

theorem below_known (x : D) : Below (.data x true : Val D) (.data x true) :=
  Below.data (Data.le_refl _) (fun _ => ⟨rfl, rfl⟩)

theorem foldV_below {av Av : Val D} {r R : D → Val D} (ha : Below av Av)
    (hr : ∀ x, Below (r x) (R x)) : Below (foldV av r) (foldV Av R) := by
  refine Below.data (foldD_mono (fun x => (hr x).dpart.1) ha.dpart.1) (fun hk => ?_)
  simp at hk
  obtain ⟨e₁, k₁⟩ := ha.dpart.2 hk.1
  have hall := (allKnown_iff R).mp hk.2
  have e₂ : (fun x => (r x).dpart) = fun x => (R x).dpart :=
    funext fun x => ((hr x).dpart.2 (hall x)).1
  have k₂ : allKnown r = true :=
    (allKnown_iff r).mpr fun x => ((hr x).dpart.2 (hall x)).2
  rw [e₁, e₂, k₁, k₂]
  exact ⟨rfl, rfl⟩

theorem needsV_below {av Av : Val D} {r R : D → Val D} (ha : Below av Av)
    (hr : ∀ x, Below (r x) (R x)) : Below (needsV av r) (needsV Av R) :=
  Below.data (foldNeeds_mono (fun x => (hr x).dpart.1) ha.dpart.1)
    (fun hk => Bool.noConfusion hk)

/-! ## Bounded inputs give bounded results -/

mutual
  /-- In a bounding environment, the result bounds the result [28.3]. -/
  theorem Eval.bounded {e : Term D} {ρ Γ r R : Val D} (hρ : Below ρ Γ) (h : Eval e ρ r)
      (h' : Eval e Γ R) : Below r R :=
    match e, ρ, Γ, r, R, hρ, h, h' with
    | _, _, _, _, _, hρ, .var i _, .var _ _ => lookup_below hρ i
    | _, _, _, _, _, _, .const _ _, .const _ _ =>
      Below.data (Data.le_refl _) (fun _ => ⟨rfl, rfl⟩)
    | _, _, _, _, _, hρ, .pair h₁ h₂, .pair h₁' h₂' =>
      mkPair_below (Eval.bounded hρ h₁ h₁') (Eval.bounded hρ h₂ h₂')
    | _, _, _, _, _, hρ, .fst h₁, .fst h₁' => fst_below (Eval.bounded hρ h₁ h₁')
    | _, _, _, _, _, hρ, .snd h₁, .snd h₁' => snd_below (Eval.bounded hρ h₁ h₁')
    | _, _, _, _, _, hρ, .box h₁, .box h₁' => mkBox_below (Eval.bounded hρ h₁ h₁')
    | _, _, _, _, _, hρ, .unbox h₁, .unbox h₁' => unbox_below (Eval.bounded hρ h₁ h₁')
    | _, _, _, _, _, hρ, .prim h₁ h₂, .prim h₁' h₂' =>
      primV_below _ (Eval.bounded hρ h₁ h₁') (Eval.bounded hρ h₂ h₂')
    | _, _, _, _, _, hρ, .sum h₁ h₂, .sum h₁' h₂' =>
      Below.alt (Eval.bounded hρ h₁ h₁') (Eval.bounded hρ h₂ h₂')
    | _, _, _, _, _, hρ, .ascribe h₁ h₂, .ascribe h₁' h₂' =>
      fit_below (Eval.bounded hρ h₁ h₁') (Eval.bounded hρ h₂ h₂')
    | _, _, _, _, _, hρ, .define h₁ h₂, .define h₁' h₂' =>
      Eval.bounded (Below.pair (Eval.bounded hρ h₁ h₁') hρ) h₂ h₂'
    | _, _, _, _, _, hρ, .lam h₁, .lam h₁' => Below.clo (Eval.bounded hρ h₁ h₁') hρ
    | _, _, _, _, _, hρ, .arrow h₁ h₂, .arrow h₁' h₂' =>
      Below.arrow (Eval.bounded hρ h₁ h₁') (Eval.bounded hρ h₂ h₂')
    | _, _, _, _, _, hρ, .app h₁ h₂ h₃, .app h₁' h₂' h₃' =>
      Apply.bounded (Eval.bounded hρ h₁ h₁') (Eval.bounded hρ h₂ h₂') h₃ h₃'
    | _, _, _, _, _, hρ, .fold h₁ h₂ h₃, .fold h₁' h₂' h₃' =>
      foldV_below (Eval.bounded hρ h₂ h₂') fun x =>
        Apply.bounded (Eval.bounded hρ h₁ h₁') (below_known x) (h₃ x) (h₃' x)
    | _, _, _, _, _, hρ, .moved h₁, .moved h₁' => shiftV_below _ (Eval.bounded hρ h₁ h₁')
  termination_by structural h
  theorem Apply.bounded {f F a A r R : Val D} (hf : Below f F) (ha : Below a A)
      (h : Apply f a r) (h' : Apply F A R) : Below r R :=
    match f, a, r, h, hf, ha with
    | _, _, _, .fn hfun hrun, hf, ha => by
      obtain ⟨F₀, hF₀, hb, hw⟩ := below_fun hf hfun
      obtain ⟨x, hx, hR⟩ := apply_wraps hw h'
      exact below_of_wrap
        (Run.bounded hb hF₀ (fit_below ha (dom_below hb)) hrun (apply_fn_inv hF₀ hx)) hR
    | _, _, _, .alt h₁ h₂, hf, ha => by
      rcases below_alt_inv hf with ⟨habs, A', rfl⟩ | ⟨U, V, hu, hv, hw⟩
      · obtain ⟨x, rfl⟩ := apply_maybe_opt h'
        exact below_absent_opt (apply_absent _ habs (Apply.alt h₁ h₂)) _
      · obtain ⟨x, hx, hR⟩ := apply_wraps hw h'
        cases hx with
        | alt hx₁ hx₂ =>
          exact below_of_wrap
            (Below.alt (Apply.bounded hu ha h₁ hx₁) (Apply.bounded hv ha h₂ hx₂)) hR
        | fn hfun _ => simp [Val.isFun] at hfun
    | _, _, _, .maybe h₁, hf, ha => by
      rcases below_maybe_inv hf with ⟨habs, A', rfl⟩ | ⟨U, hu, hw⟩
      · obtain ⟨x, rfl⟩ := apply_maybe_opt h'
        exact below_absent_opt (apply_absent _ habs (Apply.maybe h₁)) _
      · obtain ⟨x, hx, hR⟩ := apply_wraps hw h'
        cases hx with
        | maybe hx₁ => exact below_of_wrap (below_opt_opt (Apply.bounded hu ha h₁ hx₁)) hR
        | fn hfun _ => simp [Val.isFun] at hfun
    | _, _, _, .data, hf, _ => by
      rcases below_data_inv hf with ⟨_, A', rfl⟩ | ⟨B, kB, hk, hw⟩
      · obtain ⟨x, rfl⟩ := apply_maybe_opt h'
        exact below_absent_opt (show (Val.data bot _ : Val D).absent from rfl) _
      · obtain ⟨x, hx, hR⟩ := apply_wraps hw h'
        cases hx with
        | data =>
          exact below_of_wrap (Below.data (Data.le_refl _) (fun hkk => ⟨rfl, hk hkk⟩)) hR
        | fn hfun _ => simp [Val.isFun] at hfun
    | _, _, _, .pair, hf, _ => by
      obtain ⟨U, V, hw⟩ := below_pair_inv hf
      obtain ⟨x, hx, hR⟩ := apply_wraps hw h'
      cases hx with
      | pair => exact below_of_wrap below_nothing hR
      | fn hfun _ => simp [Val.isFun] at hfun
    | _, _, _, .box, hf, _ => by
      obtain ⟨U, hw⟩ := below_box_inv hf
      obtain ⟨x, hx, hR⟩ := apply_wraps hw h'
      cases hx with
      | box => exact below_of_wrap below_nothing hR
      | fn hfun _ => simp [Val.isFun] at hfun
  termination_by structural h
  theorem Run.bounded {f F p P r R : Val D} (hf : Below f F) (hF : F.isFun = true)
      (hp : Below p P) (h : Run f p r) (h' : Run F P R) : Below r R :=
    match f, p, r, h, hf, hp with
    | _, _, _, .clo_none hn, hf, hp => by
      cases hf with
      | clo hd hρ =>
        cases h' with
        | clo_none _ => exact below_nothing
        | clo hpres _ => exact absurd (hp.present hpres) (not_present_of_absent hn)
        | clo_maybe _ _ _ => exact below_absent_opt absent_nothing _
        | other hnf => simp [Val.isFun] at hnf
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, _, .clo hpres hbody, hf, hp => by
      cases hf with
      | clo hd hρ =>
        cases h' with
        | clo_none hn' => exact absurd hpres (not_present_of_absent (hp.absent hn'))
        | clo _ hbody' => exact Eval.bounded (Below.pair hp hρ) hbody hbody'
        | clo_maybe _ _ hbody' => exact below_opt (Eval.bounded (Below.pair hp hρ) hbody hbody')
        | other hnf => simp [Val.isFun] at hnf
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, _, .clo_maybe hn hnp hbody, hf, hp => by
      cases hf with
      | clo hd hρ =>
        cases h' with
        | clo_none hn' => exact absurd (hp.absent hn') hn
        | clo hpres' _ => exact absurd (hp.present hpres') hnp
        | clo_maybe _ _ hbody' =>
          exact below_opt_opt (Eval.bounded (Below.pair hp hρ) hbody hbody')
        | other hnf => simp [Val.isFun] at hnf
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, _, .arrow_none hn, hf, hp => by
      cases hf with
      | arrow ha hb =>
        cases h' with
        | arrow_none _ => exact below_nothing
        | arrow hpres => exact absurd (hp.present hpres) (not_present_of_absent hn)
        | arrow_maybe _ _ => exact below_absent_opt absent_nothing _
        | other hnf => simp [Val.isFun] at hnf
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, _, .arrow hpres, hf, hp => by
      cases hf with
      | arrow ha hb =>
        cases h' with
        | arrow_none hn' => exact absurd hpres (not_present_of_absent (hp.absent hn'))
        | arrow _ => exact hb
        | arrow_maybe _ _ => exact below_opt hb
        | other hnf => simp [Val.isFun] at hnf
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, _, .arrow_maybe hn hnp, hf, hp => by
      cases hf with
      | arrow ha hb =>
        cases h' with
        | arrow_none hn' => exact absurd (hp.absent hn') hn
        | arrow hpres' => exact absurd (hp.present hpres') hnp
        | arrow_maybe _ _ => exact below_opt_opt hb
        | other hnf => simp [Val.isFun] at hnf
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, _, .cast h₁ h₂, hf, hp => by
      cases hf with
      | cast hg ht hT =>
        cases h' with
        | cast h₁' h₂' =>
          exact fit_below (Apply.bounded hg hp h₁ h₁') (Res.bounded ht hT hp h₂ h₂')
        | other hnf => simp [Val.isFun] at hnf
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, _, .other hnf, hf, _ => by
      have h₁ := hf.isFun hF
      rw [hnf] at h₁
      exact Bool.noConfusion h₁
  termination_by structural h
  theorem Res.bounded {t T p P s S : Val D} (ht : Below t T) (hT : T.isFun = true)
      (hp : Below p P) (h : Res t p s) (h' : Res T P S) : Below s S :=
    match t, p, s, h, ht, hp with
    | _, _, _, .arrow, ht, _ => by
      cases ht with
      | arrow ha hb =>
        cases h' with
        | arrow => exact hb
        | other hna _ => simp [Val.isArrow] at hna
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hT
    | _, _, _, .other hna hrun, ht, hp => by
      cases h' with
      | arrow =>
        cases ht with
        | arrow _ _ => simp [Val.isArrow] at hna
      | other _ hrun' => exact Run.bounded ht hT hp hrun hrun'
  termination_by structural h
end

/-! ## Every function runs on every parameter -/

theorem run_any : ∀ (f p : Val D), ∃ r, Run f p r
  | .clo d e ρ, p => by
    rcases Classical.em p.absent with hn | hn
    · exact ⟨_, Run.clo_none hn⟩
    · obtain ⟨r, hr⟩ := terminates e (.pair p ρ)
      rcases Classical.em p.present with hp | hp
      · exact ⟨_, Run.clo hp hr⟩
      · exact ⟨_, Run.clo_maybe hn hp hr⟩
  | .arrow a b, p => by
    rcases Classical.em p.absent with hn | hn
    · exact ⟨_, Run.arrow_none hn⟩
    · rcases Classical.em p.present with hp | hp
      · exact ⟨_, Run.arrow hp⟩
      · exact ⟨_, Run.arrow_maybe hn hp⟩
  | .cast g t, p => by
    obtain ⟨r, hr⟩ := (apply_total g (all_good g) p (all_good p)).1
    cases ht : t.isArrow with
    | false =>
      obtain ⟨s, hs⟩ := run_any t p
      exact ⟨_, Run.cast hr (Res.other ht hs)⟩
    | true =>
      cases t with
      | arrow a b => exact ⟨_, Run.cast hr Res.arrow⟩
      | data _ _ => simp [Val.isArrow] at ht
      | pair _ _ => simp [Val.isArrow] at ht
      | box _ => simp [Val.isArrow] at ht
      | alt _ _ => simp [Val.isArrow] at ht
      | maybe _ => simp [Val.isArrow] at ht
      | clo _ _ _ => simp [Val.isArrow] at ht
      | cast _ _ => simp [Val.isArrow] at ht
  | .data _ _, _ => ⟨_, Run.other rfl⟩
  | .pair _ _, _ => ⟨_, Run.other rfl⟩
  | .box _, _ => ⟨_, Run.other rfl⟩
  | .alt _ _, _ => ⟨_, Run.other rfl⟩
  | .maybe _, _ => ⟨_, Run.other rfl⟩

theorem res_any (t p : Val D) : ∃ s, Res t p s := by
  cases ht : t.isArrow with
  | false =>
    obtain ⟨s, hs⟩ := run_any t p
    exact ⟨s, Res.other ht hs⟩
  | true =>
    cases t with
    | arrow a b => exact ⟨_, Res.arrow⟩
    | data _ _ => simp [Val.isArrow] at ht
    | pair _ _ => simp [Val.isArrow] at ht
    | box _ => simp [Val.isArrow] at ht
    | alt _ _ => simp [Val.isArrow] at ht
    | maybe _ => simp [Val.isArrow] at ht
    | clo _ _ _ => simp [Val.isArrow] at ht
    | cast _ _ => simp [Val.isArrow] at ht

/-! ## What is dropped in a run is dropped in the check -/

theorem wraps_dropsApply {F F₀ A : Val D} (hw : Wraps F F₀) :
    DropsApply F₀ A → DropsApply F A := by
  induction hw with
  | here _ => exact id
  | maybe _ ih => exact fun h => DropsApply.maybe (ih h)

/-- Applying nothing drops nothing. -/
theorem dropsApply_not_absent : ∀ (f : Val D) {a : Val D}, f.absent → ¬ DropsApply f a
  | .data _ _, _, _, h => by
    cases h with
    | fn hfun _ => simp [Val.isFun] at hfun
  | .alt u v, _, hf, h => by
    cases h with
    | alt_left h₁ => exact dropsApply_not_absent u hf.1 h₁
    | alt_right h₁ => exact dropsApply_not_absent v hf.2 h₁
    | fn hfun _ => simp [Val.isFun] at hfun
  | .maybe u, _, hf, h => by
    cases h with
    | maybe h₁ => exact dropsApply_not_absent u hf h₁
    | fn hfun _ => simp [Val.isFun] at hfun
  | .pair _ _, _, hf, _ => hf
  | .box _, _, hf, _ => hf
  | .clo _ _ _, _, hf, _ => hf
  | .cast _ _, _, hf, _ => hf
  | .arrow _ _, _, hf, _ => hf

theorem below_isArrow {t T : Val D} (h : Below t T) : T.isArrow = true → t.isArrow = true := by
  cases h <;> first | exact fun h => h | (intro hf; simp [Val.isArrow] at hf)

mutual
  /-- What is dropped in an environment is dropped in every environment that bounds it. -/
  theorem Drops.bounded {e : Term D} {ρ Γ : Val D} (hρ : Below ρ Γ) (h : Drops e ρ) :
      Drops e Γ :=
    match e, ρ, h, hρ with
    | _, _, .part hm h₁, hρ => Drops.part hm (Drops.bounded hρ h₁)
    | _, _, .fst (e := e') h₁ hl, hρ => by
      obtain ⟨V, hV⟩ := terminates e' Γ
      exact Drops.fst hV (lostPair_below (Eval.bounded hρ h₁ hV) hl)
    | _, _, .snd (e := e') h₁ hl, hρ => by
      obtain ⟨V, hV⟩ := terminates e' Γ
      exact Drops.snd hV (lostPair_below (Eval.bounded hρ h₁ hV) hl)
    | _, _, .unbox (e := e') h₁ hl, hρ => by
      obtain ⟨V, hV⟩ := terminates e' Γ
      exact Drops.unbox hV (lostBox_below (Eval.bounded hρ h₁ hV) hl)
    | _, _, .prim_left (a := a') h₁ hl, hρ => by
      obtain ⟨X, hX⟩ := terminates a' Γ
      exact Drops.prim_left hX (lostData_below (Eval.bounded hρ h₁ hX) hl)
    | _, _, .prim_right (b := b') h₁ hl, hρ => by
      obtain ⟨Y, hY⟩ := terminates b' Γ
      exact Drops.prim_right hY (lostData_below (Eval.bounded hρ h₁ hY) hl)
    | _, _, .ascribe (e := e') (T := T') h₁ h₂ hl, hρ => by
      obtain ⟨V, hV⟩ := terminates e' Γ
      obtain ⟨T, hT⟩ := terminates T' Γ
      exact Drops.ascribe hV hT
        (lost_below (Eval.bounded hρ h₂ hT) (Eval.bounded hρ h₁ hV) hl)
    | _, _, .define (v := v') h₁ h₂, hρ => by
      obtain ⟨X, hX⟩ := terminates v' Γ
      exact Drops.define hX (Drops.bounded (Below.pair (Eval.bounded hρ h₁ hX) hρ) h₂)
    | _, _, .app_fun (f := f') (a := a') h₁ h₂ hl ha, hρ => by
      obtain ⟨F, hF⟩ := terminates f' Γ
      obtain ⟨A, hA⟩ := terminates a' Γ
      exact Drops.app_fun hF hA (lostFun_below (Eval.bounded hρ h₁ hF) hl)
        (fun hAabs => ha ((Eval.bounded hρ h₂ hA).absent hAabs))
    | _, _, .app_arg (f := f') (a := a') h₁ h₂ hn hl, hρ => by
      obtain ⟨F, hF⟩ := terminates f' Γ
      obtain ⟨A, hA⟩ := terminates a' Γ
      have hf := Eval.bounded hρ h₁ hF
      exact Drops.app_arg hF hA (fun hFabs => hn (hf.absent hFabs))
        (lost_below (dom_below (below_sure hf hn)) (Eval.bounded hρ h₂ hA) hl)
    | _, _, .app_run (f := f') (a := a') h₁ h₂ h₃, hρ => by
      obtain ⟨F, hF⟩ := terminates f' Γ
      obtain ⟨A, hA⟩ := terminates a' Γ
      exact Drops.app_run hF hA
        (DropsApply.bounded (Eval.bounded hρ h₁ hF) (Eval.bounded hρ h₂ hA) h₃)
    | _, _, .fold_value (f := f') (a := a') h₁ hl, hρ => by
      obtain ⟨A, hA⟩ := terminates a' Γ
      exact Drops.fold_value (f := f') hA (lostData_below (Eval.bounded hρ h₁ hA) hl)
    | _, _, .fold_fun (f := f') (a := a') h₁ h₂ hl ha, hρ => by
      obtain ⟨F, hF⟩ := terminates f' Γ
      obtain ⟨A, hA⟩ := terminates a' Γ
      exact Drops.fold_fun hF hA (lostFun_below (Eval.bounded hρ h₁ hF) hl)
        (fun hAabs => ha ((Eval.bounded hρ h₂ hA).absent hAabs))
    | _, _, .fold_needs (f := f') (a := a') h₁ h₂ h₃ hn hl, hρ => by
      obtain ⟨F, hF⟩ := terminates f' Γ
      obtain ⟨A, hA⟩ := terminates a' Γ
      have hf := Eval.bounded hρ h₁ hF
      have hall : ∀ x : D, ∃ R, Apply F (.data x true) R := fun x =>
        (apply_total F (all_good F) _ (all_good _)).1
      have hR := fun x => Classical.choose_spec (hall x)
      exact Drops.fold_needs hF hA hR (fun hFabs => hn (hf.absent hFabs))
        (lost_below (dom_below (below_sure hf hn))
          (needsV_below (Eval.bounded hρ h₂ hA) fun x =>
            Apply.bounded hf (below_known x) (h₃ x) (hR x)) hl)
    | _, _, .fold_handler (f := f') (a := a') h₁ hx hd, hρ => by
      obtain ⟨F, hF⟩ := terminates f' Γ
      have hf := Eval.bounded hρ h₁ hF
      exact Drops.fold_handler (a := a') hF (Data.le_trans hx (dom_below hf).dpart.1)
        (DropsApply.bounded hf (below_known _) hd)
    | _, _, .fold_result (f := f') (a := a') h₁ hx ha hl, hρ => by
      obtain ⟨F, hF⟩ := terminates f' Γ
      have hf := Eval.bounded hρ h₁ hF
      obtain ⟨R, hR⟩ := (apply_total F (all_good F) _ (all_good _)).1
      exact Drops.fold_result (a := a') hF (Data.le_trans hx (dom_below hf).dpart.1) hR
        (lostData_below (Apply.bounded hf (below_known _) ha hR) hl)
  termination_by structural h
  theorem DropsApply.bounded {f F a A : Val D} (hf : Below f F) (ha : Below a A)
      (h : DropsApply f a) : DropsApply F A :=
    match f, a, h, hf, ha with
    | _, _, .fn hfun hrun, hf, ha => by
      obtain ⟨F₀, hF₀, hb, hw⟩ := below_fun hf hfun
      exact wraps_dropsApply hw
        (DropsApply.fn hF₀ (DropsRun.bounded hb hF₀ (fit_below ha (dom_below hb)) hrun))
    | _, _, .alt_left h₁, hf, ha => by
      rcases below_alt_inv hf with ⟨habs, _⟩ | ⟨U, V, hu, hv, hw⟩
      · exact absurd (DropsApply.alt_left h₁) (dropsApply_not_absent _ habs)
      · exact wraps_dropsApply hw (DropsApply.alt_left (DropsApply.bounded hu ha h₁))
    | _, _, .alt_right h₁, hf, ha => by
      rcases below_alt_inv hf with ⟨habs, _⟩ | ⟨U, V, hu, hv, hw⟩
      · exact absurd (DropsApply.alt_right h₁) (dropsApply_not_absent _ habs)
      · exact wraps_dropsApply hw (DropsApply.alt_right (DropsApply.bounded hv ha h₁))
    | _, _, .maybe h₁, hf, ha => by
      rcases below_maybe_inv hf with ⟨habs, _⟩ | ⟨U, hu, hw⟩
      · exact absurd (DropsApply.maybe h₁) (dropsApply_not_absent _ habs)
      · exact wraps_dropsApply hw (DropsApply.maybe (DropsApply.bounded hu ha h₁))
  termination_by structural h
  theorem DropsRun.bounded {f F p P : Val D} (hf : Below f F) (hF : F.isFun = true)
      (hp : Below p P) (h : DropsRun f p) : DropsRun F P :=
    match f, p, h, hf, hp with
    | _, _, .clo hn hbody, hf, hp => by
      cases hf with
      | clo hd hρ =>
        exact DropsRun.clo (fun hP => hn (hp.absent hP))
          (Drops.bounded (Below.pair hp hρ) hbody)
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, .cast_arg hn hl, hf, hp => by
      cases hf with
      | cast hg ht hT =>
        exact DropsRun.cast_arg (fun hG => hn (hg.absent hG))
          (lost_below (dom_below (below_sure hg hn)) hp hl)
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, .cast_fun h₁, hf, hp => by
      cases hf with
      | cast hg ht hT => exact DropsRun.cast_fun (DropsApply.bounded hg hp h₁)
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, .cast_type hna h₁, hf, hp => by
      cases hf with
      | @cast g G t T hg ht hT =>
        have hna' : T.isArrow = false := by
          cases hk : T.isArrow with
          | false => rfl
          | true =>
            have h₂ := below_isArrow ht hk
            rw [hna] at h₂
            exact Bool.noConfusion h₂
        exact DropsRun.cast_type hna' (DropsRun.bounded ht hT hp h₁)
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, .cast_result hr hs hl, hf, hp => by
      cases hf with
      | @cast g G t T hg ht hT =>
        obtain ⟨R, hR⟩ := (apply_total G (all_good G) P (all_good P)).1
        obtain ⟨S, hS⟩ := res_any T P
        exact DropsRun.cast_result hR hS
          (lost_below (Res.bounded ht hT hp hs hS) (Apply.bounded hg hp hr hR) hl)
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
  termination_by structural h
end

/-! ## The theorem -/

/-- A check without a drop means a run without a drop: if the program drops nothing in an
environment, it drops nothing in any environment that one bounds [28.5]. -/
theorem check_sound {e : Term D} {ρ Γ : Val D} (hρ : Below ρ Γ) (h : ¬ Drops e Γ) :
    ¬ Drops e ρ :=
  fun h₀ => h (Drops.bounded hρ h₀)

/-- And the result of the check bounds the result of the run [28.3]. -/
theorem check_result {e : Term D} {ρ Γ r R : Val D} (hρ : Below ρ Γ) (h : Eval e ρ r)
    (h' : Eval e Γ R) : Below r R :=
  Eval.bounded hρ h h'

/-- The data in the result of the run is within the data in the result of the check [28.3]. -/
theorem check_result_within {e : Term D} {ρ Γ r R : Val D} (hρ : Below ρ Γ) (h : Eval e ρ r)
    (h' : Eval e Γ R) : le r.dpart R.dpart :=
  (Eval.bounded hρ h h').dpart.1

/-- Checking one level up: the program one level up, in an environment that bounds the values
one level up. If that drops nothing, the program drops nothing [28.6]. -/
theorem check_one_level_up {e : Term D} {ρ Γ : Val D} (hρ : Below (shiftV 1 ρ) Γ)
    (h : ¬ Drops (e.shift 1) Γ) : ¬ Drops e ρ :=
  fun h₀ => check_sound hρ h ((drops_shift_iff 1 e ρ).mpr h₀)

/-- And its result bounds the lift of the result [28.6]. -/
theorem check_one_level_up_result {e : Term D} {ρ Γ r T : Val D} (hρ : Below (shiftV 1 ρ) Γ)
    (h : Eval e ρ r) (h' : Eval (e.shift 1) Γ T) : Below (shiftV 1 r) T :=
  Eval.bounded hρ (Eval.shift 1 h) h'

/-! ## A check -/

/-- The identity on `T`, given "some value within `T`", drops nothing [28.7]. -/
theorem identity_checks (T : D) (ρ : Val D) :
    ¬ Drops (.app (.lam (.const T) (.var 0)) (.var 0)) (.pair (.data T false) ρ) := by
  intro h
  cases h with
  | part hm h₁ =>
    simp only [Term.parts, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl
    · cases h₁ with
      | part hm' h₂ =>
        simp only [Term.parts, List.mem_cons, List.mem_nil_iff, or_false] at hm'
        subst hm'
        exact not_drops_const _ _ h₂
    · exact not_drops_var _ _ h₁
  | app_fun hf _ hl _ =>
    cases hf with
    | lam hd => exact hl
  | app_arg hf ha _ hl =>
    cases hf with
    | lam hd =>
      cases hd
      cases ha
      rcases hl with hl | ⟨_, hl⟩
      · exact hl (Data.le_refl T)
      · simp [Val.sure, Val.dom, Val.known] at hl
  | app_run hf ha h₃ =>
    cases hf with
    | lam hd =>
      cases hd
      cases ha
      cases h₃ with
      | fn _ hr =>
        cases hr with
        | clo _ hb => exact not_drops_var _ _ hb

/-- So it drops nothing on any value within `T`: checked once, true for every input [28.7]. -/
theorem identity_runs {d T : D} (h : le d T) :
    ¬ Drops (.app (.lam (.const T) (.var 0)) (.var 0)) (.pair (.data d true) (.nothing : Val D)) :=
  check_sound (Below.pair (below_type h true) below_nothing) (identity_checks T .nothing)

end Nagelfluh.Evaluator
