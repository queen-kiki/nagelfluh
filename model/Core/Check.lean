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
      (a = bot → A = bot) → Below (.data a ka) (.data A kA)
  | pair {a b A B : Val D} : Below a A → Below b B → Below (.pair a b) (.pair A B)
  | box {a A : Val D} : Below a A → Below (.box a) (.box A)
  | alt {a b A B : Val D} : Below a A → Below b B → Below (.alt a b) (.alt A B)
  | maybe {a A : Val D} : Below a A → Below (.maybe a) (.maybe A)
  | clo {d d' : Val D} {e : Term D} {ρ ρ' : Val D} : Below d d' → Below ρ ρ' →
      Below (.clo d e ρ) (.clo d' e ρ')
  | cast {g G t T : Val D} : Below g G → Below t T → (t.isFun = true → T.isFun = true) →
      Below (.cast g t) (.cast G T)
  | arrow {a b A B : Val D} : Below a A → Below b B → Below (.arrow a b) (.arrow A B)
  | some {t T : Val D} : Below t T → (t.isFun = true → T.isFun = true) →
      Below (.some t) (.some T)
  /-- Nothing is bounded by anything that may be nothing. -/
  | maybe_none {v A : Val D} : v.absent → Below v (.maybe A)
  | maybe_some {v A : Val D} : Below v A → Below v (.maybe A)

theorem absent_nothing : (Val.nothing : Val D).absent := rfl

theorem below_nothing : Below (Val.nothing : Val D) .nothing :=
  Below.data (Data.le_refl _) (fun _ => ⟨rfl, rfl⟩) (fun h => h)

/-- Data is bounded by any bigger data, or nothing. -/
theorem below_data_maybe {m M : D} (h : le m M) (k : Bool) :
    Below (.data m k) (.maybe (.data M false)) := by
  by_cases hm : m = bot
  · exact Below.maybe_none hm
  · exact Below.maybe_some (Below.data h (fun hk => Bool.noConfusion hk) (fun e => absurd e hm))

theorem below_maybe_maybe {m M : D} (h : le m M) :
    Below (.maybe (.data m false)) (.maybe (.data M false)) := by
  by_cases hm : m = bot
  · exact Below.maybe_none hm
  · exact Below.maybe (Below.data h (fun hk => Bool.noConfusion hk) (fun e => absurd e hm))

/-- Data bounds itself. -/
theorem below_refl' (d : D) {k : Bool} : Below (.data d k : Val D) (.data d k) :=
  Below.data (Data.le_refl _) (fun hk => ⟨rfl, hk⟩) (fun h => h)

theorem inf_eq_left {a b : D} (h : le a b) : inf a b = a :=
  Data.le_antisymm (inf_le_left a b) (le_inf (Data.le_refl a) h)

/-- A value within a type is bounded by "some value within that type" [28.2]. -/
theorem below_type {d T : D} (h : le d T) (hd : d ≠ bot) (k : Bool) :
    Below (.data d k) (.data T false) :=
  Below.data h (fun hk => Bool.noConfusion hk) (fun e => absurd e hd)

/-- Any value within a type, nothing too, is bounded by "some value within that type, or
nothing" [28.2]. -/
theorem below_type_maybe {d T : D} (h : le d T) (k : Bool) :
    Below (.data d k) (.maybe (.data T false)) :=
  below_data_maybe h k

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
  | some _ _ _ => intro hk; simp [Val.known] at hk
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
  | some _ _ _ => exact fun h => h
  | maybe_none hv => exact fun _ => hv
  | maybe_some _ ih => exact ih

/-- What is bounded by something certain is certain. -/
theorem Below.present {v V : Val D} (h : Below v V) : V.present → v.present := by
  induction h with
  | @data a A ka kA h₁ h₂ h₃ => exact fun hA ha => hA (h₃ ha)
  | pair _ _ _ _ => exact fun h => h
  | box _ _ => exact fun h => h
  | alt _ _ iha ihb => exact Or.imp iha ihb
  | maybe _ _ => exact fun h => h.elim
  | clo _ _ _ _ => exact fun h => h
  | cast _ _ _ _ _ => exact fun h => h
  | arrow _ _ _ _ => exact fun h => h
  | some _ _ _ => exact fun h => h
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
  | .some _, h => h.elim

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
  | some _ _ _ => exact ⟨Data.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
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
  | data h₁ h₂ h₃ => exact Below.maybe (Below.data h₁ h₂ h₃)
  | pair ha hb => exact Below.maybe (Below.pair ha hb)
  | box ha => exact Below.maybe (Below.box ha)
  | alt ha hb => exact Below.maybe (Below.alt ha hb)
  | maybe ha => exact Below.maybe ha
  | clo hd hρ => exact Below.maybe (Below.clo hd hρ)
  | cast hg ht hT => exact Below.maybe (Below.cast hg ht hT)
  | arrow ha hb => exact Below.maybe (Below.arrow ha hb)
  | some ht hT => exact Below.maybe (Below.some ht hT)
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
    | some t => exact Below.maybe ha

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
  | .some _, h => h.elim

theorem absent_snd : ∀ {v : Val D}, v.absent → v.snd.absent
  | .data _ _, _ => rfl
  | .alt _ _, h => ⟨absent_snd h.1, absent_snd h.2⟩
  | .maybe _, h => (absent_opt _).mpr (absent_snd h)
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim
  | .some _, h => h.elim

theorem absent_unbox : ∀ {v : Val D}, v.absent → v.unbox.absent
  | .data _ _, _ => rfl
  | .alt _ _, h => ⟨absent_unbox h.1, absent_unbox h.2⟩
  | .maybe _, h => (absent_opt _).mpr (absent_unbox h)
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim
  | .some _, h => h.elim

theorem absent_dom : ∀ {v : Val D}, v.absent → v.dom.absent
  | .data _ _, _ => rfl
  | .alt _ _, h => ⟨absent_dom h.1, absent_dom h.2⟩
  | .maybe a, h => absent_dom (v := a) h
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim
  | .some _, h => h.elim

theorem absent_lookup : ∀ {v : Val D} (i : Nat), v.absent → (lookup v i).absent
  | .data _ _, _, _ => rfl
  | .alt _ _, _, _ => rfl
  | .maybe _, i, h => (absent_opt _).mpr (absent_lookup i h)
  | .pair _ _, _, h => h.elim
  | .box _, _, h => h.elim
  | .clo _ _ _, _, h => h.elim
  | .cast _ _, _, h => h.elim
  | .arrow _ _, _, h => h.elim
  | .some _, _, h => h.elim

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
  | .some _, h => h.elim

theorem absent_fitBox (fa : Val D → Val D) : ∀ {t : Val D}, t.absent → (fitBox t fa).absent
  | .data _ _, _ => rfl
  | .alt _ _, h => ⟨absent_fitBox fa h.1, absent_fitBox fa h.2⟩
  | .maybe _, h => (absent_opt _).mpr (absent_fitBox fa h)
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim
  | .some _, h => h.elim

theorem absent_fitFn (g : Val D) : ∀ {t : Val D}, t.absent → (fitFn g t).absent
  | .data _ _, _ => rfl
  | .alt _ _, h => ⟨absent_fitFn g h.1, absent_fitFn g h.2⟩
  | .maybe _, h => (absent_opt _).mpr (absent_fitFn g h)
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim
  | .some _, h => h.elim

/-- Nothing fitted is nothing. -/
theorem absent_fit (t : Val D) : ∀ {v : Val D}, v.absent → (fit t v).absent
  | .data d k, h => by
    have hd : d = bot := h
    show (fitData t d k).absent
    have hb : inf d t.dpart = bot := by rw [hd, bot_inf]
    rcases fitData_forms t d k with e | e | e <;> rw [e] <;> exact hb
  | .alt _ _, h => ⟨absent_fit t h.1, absent_fit t h.2⟩
  | .maybe _, h => (absent_opt _).mpr (absent_fit t h)
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim
  | .some _, h => h.elim

/-! ## The parts of the rules keep bounds -/

theorem fst_below {v V : Val D} (h : Below v V) : Below v.fst V.fst := by
  induction h with
  | data h₁ h₂ => exact Below.data (Data.le_refl _) (fun hk => ⟨rfl, (h₂ hk).2⟩) (fun h => h)
  | pair ha _ _ _ => exact ha
  | box _ _ => exact below_nothing
  | alt _ _ iha ihb => exact Below.alt iha ihb
  | maybe _ ih => exact below_opt_opt ih
  | clo _ _ _ _ => exact below_nothing
  | cast _ _ _ _ _ => exact below_nothing
  | arrow _ _ _ _ => exact below_nothing
  | some _ _ _ => exact below_nothing
  | maybe_none hv => exact below_absent_opt (absent_fst hv) _
  | maybe_some _ ih => exact below_opt ih

theorem snd_below {v V : Val D} (h : Below v V) : Below v.snd V.snd := by
  induction h with
  | data h₁ h₂ => exact Below.data (Data.le_refl _) (fun hk => ⟨rfl, (h₂ hk).2⟩) (fun h => h)
  | pair _ hb _ _ => exact hb
  | box _ _ => exact below_nothing
  | alt _ _ iha ihb => exact Below.alt iha ihb
  | maybe _ ih => exact below_opt_opt ih
  | clo _ _ _ _ => exact below_nothing
  | cast _ _ _ _ _ => exact below_nothing
  | arrow _ _ _ _ => exact below_nothing
  | some _ _ _ => exact below_nothing
  | maybe_none hv => exact below_absent_opt (absent_snd hv) _
  | maybe_some _ ih => exact below_opt ih

theorem unbox_below {v V : Val D} (h : Below v V) : Below v.unbox V.unbox := by
  induction h with
  | data h₁ h₂ => exact Below.data (Data.le_refl _) (fun hk => ⟨rfl, (h₂ hk).2⟩) (fun h => h)
  | pair _ _ _ _ => exact below_nothing
  | box ha _ => exact ha
  | alt _ _ iha ihb => exact Below.alt iha ihb
  | maybe _ ih => exact below_opt_opt ih
  | clo _ _ _ _ => exact below_nothing
  | cast _ _ _ _ _ => exact below_nothing
  | arrow _ _ _ _ => exact below_nothing
  | some _ _ _ => exact below_nothing
  | maybe_none hv => exact below_absent_opt (absent_unbox hv) _
  | maybe_some _ ih => exact below_opt ih

/-- What bounds a value that is something bounds it as what it is when it is something. -/
theorem below_sure {v V : Val D} (h : Below v V) : ¬ v.absent → Below v.sure V.sure := by
  induction h with
  | data h₁ h₂ h₃ => exact fun _ => Below.data h₁ h₂ h₃
  | pair ha hb _ _ => exact fun _ => Below.pair ha hb
  | box ha _ => exact fun _ => Below.box ha
  | alt ha hb _ _ => exact fun _ => Below.alt ha hb
  | maybe _ ih => exact fun hn => ih hn
  | clo hd hρ _ _ => exact fun _ => Below.clo hd hρ
  | cast hg ht hT _ _ => exact fun _ => Below.cast hg ht hT
  | arrow ha hb _ _ => exact fun _ => Below.arrow ha hb
  | some ht hT _ => exact fun _ => Below.some ht hT
  | maybe_none hv => exact fun hn => (hn hv).elim
  | maybe_some _ ih => exact fun hn => ih hn

/-- Data fitted at a type keeps bounds. -/
theorem fitData_below {a A : D} {ka kA : Bool} (h₁ : le a A)
    (h₂ : kA = true → a = A ∧ ka = true) (h₃ : a = bot → A = bot) {t T : Val D}
    (ht : Below t T) : Below (fitData t a ka) (fitData T A kA) := by
  obtain ⟨hd, hk⟩ := ht.dpart
  have hle := inf_mono h₁ hd
  show Below (fitData t a ka) (fitData T A kA)
  by_cases hK : (kA && T.dknown) = true
  · have hK' := hK
    simp at hK'
    obtain ⟨e₁, e₂⟩ := h₂ hK'.1
    obtain ⟨e₃, e₄⟩ := hk hK'.2
    rw [fitData_known hK, fitData_known (by simp [e₂, e₄]), e₁, e₃]
    exact below_refl' _
  · by_cases hS : T.dknown = true ∧ le A T.dpart
    · obtain ⟨e₃, e₄⟩ := hk hS.1
      have hat : le a t.dpart := by rw [e₃]; exact Data.le_trans h₁ hS.2
      have hbot : inf a t.dpart = bot → inf A T.dpart = bot := fun e => by
        rw [inf_eq_left hat] at e
        rw [h₃ e, bot_inf]
      rw [fitData_some hK hS]
      by_cases hk' : (ka && t.dknown) = true
      · rw [fitData_known hk']
        exact Below.data hle (fun h => Bool.noConfusion h) hbot
      · rw [fitData_some hk' ⟨e₄, hat⟩]
        exact Below.data hle (fun h => Bool.noConfusion h) hbot
    · rw [fitData_maybe hK hS]
      rcases fitData_forms t a ka with e | e | e <;> rw [e]
      · exact below_data_maybe hle _
      · exact below_data_maybe hle _
      · exact below_maybe_maybe hle

theorem absent_narrow (G : Val D) : ∀ {v : Val D}, v.absent → (narrow G v).absent
  | .data d k, h => by
    have hd : d = bot := h
    have hb : inf d G.dpart = bot := by rw [hd, bot_inf]
    show (fitData G d k).absent
    rcases fitData_forms G d k with e | e | e <;> rw [e] <;> exact hb
  | .alt _ _, h => ⟨absent_narrow G h.1, absent_narrow G h.2⟩
  | .maybe _, h => (absent_opt _).mpr (absent_narrow G h)
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim
  | .some _, h => h.elim

/-- A bounded type narrowed to bounded data is bounded. -/
theorem narrow_below {c C : Val D} (hc : Below c C) {t T : Val D} (h : Below t T) :
    Below (narrow c t) (narrow C T) := by
  induction h with
  | data h₁ h₂ h₃ => exact fitData_below h₁ h₂ h₃ hc
  | pair ha hb _ _ => exact Below.pair ha hb
  | box ha _ => exact Below.box ha
  | alt _ _ iha ihb => exact Below.alt iha ihb
  | maybe _ ih => exact below_opt_opt ih
  | clo hd hρ _ _ => exact Below.clo hd hρ
  | cast hg ht hT _ _ => exact Below.cast hg ht hT
  | arrow ha hb _ _ => exact Below.arrow ha hb
  | some ht hT _ => exact Below.some ht hT
  | maybe_none hv => exact below_absent_opt (absent_narrow c hv) _
  | maybe_some _ ih => exact below_opt ih

theorem dom_below {f F : Val D} (h : Below f F) : Below f.dom F.dom := by
  induction h with
  | data _ _ => exact below_nothing
  | pair _ _ _ _ => exact below_nothing
  | box _ _ => exact below_nothing
  | alt _ _ iha ihb => exact Below.alt iha ihb
  | maybe _ ih => exact Below.maybe ih
  | clo hd _ _ _ => exact hd
  | cast _ _ _ ihg iht => exact narrow_below ihg iht
  | arrow ha _ _ _ => exact ha
  | some _ _ ih => exact ih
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
  | some _ _ _ => exact fun _ => below_nothing
  | maybe_none hv => exact fun i => below_absent_opt (absent_lookup i hv) _
  | maybe_some _ ih => exact fun i => below_opt (ih i)

theorem Below.dsome {v V : Val D} (h : Below v V) : V.dsome → v.dsome := by
  induction h with
  | data _ _ h₃ => exact fun hA ha => hA (h₃ ha)
  | alt _ _ iha ihb => exact Or.imp iha ihb
  | pair _ _ _ _ => exact fun h => h
  | box _ _ => exact fun h => h
  | maybe _ _ => exact fun h => h.elim
  | clo _ _ _ _ => exact fun h => h
  | cast _ _ _ _ _ => exact fun h => h
  | arrow _ _ _ _ => exact fun h => h
  | some _ _ _ => exact fun h => h
  | maybe_none _ => exact fun h => h.elim
  | maybe_some _ _ => exact fun h => h.elim

theorem dsome_dpart : ∀ {v : Val D}, v.dsome → v.dpart ≠ bot
  | .data _ _, h => h
  | .alt a b, h => fun e => by
    rcases h with h | h
    · exact dsome_dpart h (le_bot_eq (e ▸ le_sup_left a.dpart b.dpart))
    · exact dsome_dpart h (le_bot_eq (e ▸ le_sup_right a.dpart b.dpart))
  | .maybe _, h => h.elim
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim
  | .some _, h => h.elim

theorem primV_below (o : Op D) {x X y Y : Val D} (hx : Below x X) (hy : Below y Y) :
    Below (primV o x y) (primV o X Y) := by
  obtain ⟨hx₁, hx₂⟩ := hx.dpart
  obtain ⟨hy₁, hy₂⟩ := hy.dpart
  have hle := o.mono hx₁ hy₁
  by_cases hK : (X.dknown && Y.dknown) = true
  · have hK' := hK
    simp at hK'
    obtain ⟨e₁, k₁⟩ := hx₂ hK'.1
    obtain ⟨e₂, k₂⟩ := hy₂ hK'.2
    rw [primV_known hK, primV_known (by simp [k₁, k₂]), e₁, e₂]
    exact below_refl' _
  · by_cases hS : o.total ∧ X.dsome ∧ Y.dsome
    · rw [primV_some hK hS]
      have hne : o.run x.dpart y.dpart ≠ bot :=
        hS.1 _ _ (dsome_dpart (hx.dsome hS.2.1)) (dsome_dpart (hy.dsome hS.2.2))
      have hs : o.total ∧ x.dsome ∧ y.dsome := ⟨hS.1, hx.dsome hS.2.1, hy.dsome hS.2.2⟩
      by_cases hk : (x.dknown && y.dknown) = true
      · rw [primV_known hk]
        exact Below.data hle (fun h => Bool.noConfusion h) (fun e => absurd e hne)
      · rw [primV_some hk hs]
        exact Below.data hle (fun h => Bool.noConfusion h) (fun e => absurd e hne)
    · rw [primV_maybe hK hS]
      rcases primV_forms o x y with e | e | e <;> rw [e]
      · exact below_data_maybe hle _
      · exact below_data_maybe hle _
      · exact below_maybe_maybe hle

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
  | some _ _ _ => exact below_nothing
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
  | some _ _ _ => exact below_nothing
  | maybe_none hv => exact below_absent_opt (absent_fitBox fa hv) _
  | maybe_some _ ih => exact below_opt ih

/-- A function restricted to a type keeps bounds: where the check has nothing the run has
nothing, where the check is sure the run is, and else the check says "or nothing". -/
theorem mkCast_below {g G t T : Val D} (hg : Below g G) (ht : Below t T)
    (hT : t.isFun = true → T.isFun = true) : Below (mkCast g t) (mkCast G T) := by
  have hd : Below (Val.cast g t).dom (Val.cast G T).dom := dom_below (Below.cast hg ht hT)
  rcases Classical.em (Val.cast G T).dom.absent with hN | hN
  · rw [mkCast_none hN, mkCast_none (hd.absent hN)]; exact below_nothing
  · rcases Classical.em (Val.cast G T).dom.present with hP | hP
    · rw [mkCast_some hP, mkCast_some (hd.present hP)]; exact Below.cast hg ht hT
    · rw [mkCast_maybe hN hP]
      exact mkCast_cases g t (fun v => Below v (.maybe (.cast G T)))
        (Below.maybe_none absent_nothing) (Below.maybe_some (Below.cast hg ht hT))
        (Below.maybe (Below.cast hg ht hT))

theorem fitFn_below {g G : Val D} (hg : Below g G) {t T : Val D} (h : Below t T) :
    Below (fitFn g t) (fitFn G T) := by
  induction h with
  | data _ _ => exact below_nothing
  | pair _ _ _ _ => exact below_nothing
  | box _ _ => exact below_nothing
  | alt _ _ ih₁ ih₂ => exact Below.alt ih₁ ih₂
  | maybe _ ih => exact below_opt_opt ih
  | clo hd hρ _ _ => exact mkCast_below hg (Below.clo hd hρ) (fun _ => rfl)
  | cast hg' ht hT _ _ => exact mkCast_below hg (Below.cast hg' ht hT) (fun _ => rfl)
  | arrow ha hb _ _ => exact mkCast_below hg (Below.arrow ha hb) (fun _ => rfl)
  | some ht hT _ => exact mkCast_below hg (Below.some ht hT) (fun _ => rfl)
  | maybe_none hv => exact below_absent_opt (absent_fitFn g hv) _
  | maybe_some _ ih => exact below_opt ih

/-- Fitting keeps bounds: a bounded value fitted at a bounded type is bounded by the fit of the
bounds. -/
theorem fit_below {v V : Val D} (h : Below v V) :
    ∀ {t T : Val D}, Below t T → Below (fit t v) (fit T V) := by
  induction h with
  | data h₁ h₂ h₃ => intro t T ht; exact fitData_below h₁ h₂ h₃ ht
  | pair _ _ iha ihb =>
    intro t T ht; exact fitPair_below ht (fun hs => iha hs) (fun hs => ihb hs)
  | box _ ih => intro t T ht; exact fitBox_below ht (fun hs => ih hs)
  | alt _ _ iha ihb => intro t T ht; exact Below.alt (iha ht) (ihb ht)
  | maybe _ ih => intro t T ht; exact below_opt_opt (ih ht)
  | clo hd hρ _ _ => intro t T ht; exact fitFn_below (Below.clo hd hρ) ht
  | cast hg ht' hT _ _ => intro t T ht; exact fitFn_below (Below.cast hg ht' hT) ht
  | arrow ha hb _ _ => intro t T ht; exact fitFn_below (Below.arrow ha hb) ht
  | some hu hU _ => intro t T ht; exact fitFn_below (Below.some hu hU) ht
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
  | .some _, _, _, hv => hv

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
  | .some _ => id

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
  | .some _ => id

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
  | some _ _ _ => exact fun _ h => h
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
  | .some _, h, _ => h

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
  | .some _, h, _ => h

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
  | .some _, h, _ => h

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
  | .some _, h, _ => h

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
  | some _ _ _ => exact fun h => h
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
  | some _ _ _ => exact fun h => h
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
  | some _ _ _ => exact fun h => h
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
  | some _ _ _ => exact fun h => h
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
  | some ht hT _ => exact fun _ => ⟨_, rfl, Below.some ht hT, Wraps.here _⟩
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
  | _, .data _ h₂ _ => Or.inr ⟨_, _, fun hk => (h₂ hk).2, Wraps.here _⟩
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
  | .some _, _, _, hf, _ => hf.elim

theorem shiftV_below (k : Int) {v V : Val D} (h : Below v V) :
    Below (shiftV k v) (shiftV k V) := by
  induction h with
  | data h₁ h₂ h₃ =>
    exact Below.data (sh_mono k h₁) (fun hk => by
      obtain ⟨e₁, e₂⟩ := h₂ hk
      exact ⟨by rw [e₁], e₂⟩) (fun e => by rw [h₃ ((sh_eq_bot k).mp e), sh_bot])
  | pair _ _ iha ihb => exact Below.pair iha ihb
  | box _ ih => exact Below.box ih
  | alt _ _ iha ihb => exact Below.alt iha ihb
  | maybe _ ih => exact Below.maybe ih
  | clo _ _ ihd ihρ => exact Below.clo ihd ihρ
  | cast _ _ hT ihg iht => exact Below.cast ihg iht (by simpa using hT)
  | arrow _ _ iha ihb => exact Below.arrow iha ihb
  | some _ hT ih => exact Below.some ih (by simpa using hT)
  | maybe_none hv => exact Below.maybe_none ((absent_shiftV k _).mpr hv)
  | maybe_some _ ih => exact Below.maybe_some ih

theorem below_known (x : D) : Below (.data x true : Val D) (.data x true) :=
  Below.data (Data.le_refl _) (fun _ => ⟨rfl, rfl⟩) (fun h => h)

/-- The fold in a check bounds the fold in the run. Where the check says the fold is
something, the run's fold is: the run hands the function pieces within those of the check. -/
theorem foldV_below {av Av : Val D} {r R s S : D → Val D} (ha : Below av Av)
    (hr : ∀ x, Below (r x) (R x))
    (hrS : ∀ x X, le x X → x ≠ bot → Below (r x) (S X))
    (hsS : ∀ x X, le x X → x ≠ bot → Below (s x) (S X)) :
    Below (foldV av r s) (foldV Av R S) := by
  have hmono : ∀ x, le (r x).dpart (R x).dpart := fun x => (hr x).dpart.1
  have hle := foldD_mono hmono ha.dpart.1
  by_cases hK : (Av.dknown && allKnown R) = true
  · have hk := hK
    simp at hk
    obtain ⟨e₁, k₁⟩ := ha.dpart.2 hk.1
    have hall := (allKnown_iff R).mp hk.2
    have e₂ : (fun x => (r x).dpart) = fun x => (R x).dpart :=
      funext fun x => ((hr x).dpart.2 (hall x)).1
    have k₂ : allKnown r = true :=
      (allKnown_iff r).mpr fun x => ((hr x).dpart.2 (hall x)).2
    rw [foldV_known hK, foldV_known (by rw [k₁, k₂]; rfl), e₁, e₂]
    exact below_refl' _
  · by_cases hS : foldSome Av R S
    · rw [foldV_some hK hS]
      have hav : av.dsome := ha.dsome hS.1
      have given : ∀ x, foldGiven (fun x => (r x).dpart) av.dpart x → x ≠ bot →
          ∃ X, le x X ∧ (S X).dsome := fun x hx hn => by
        obtain ⟨X, hX, hxX⟩ := foldGiven_mono hmono ha.dpart.1 hx
        exact ⟨X, hxX, hS.2 X hX (fun e => hn (le_bot_eq (e ▸ hxX)))⟩
      have hsome : foldSome av r s := ⟨hav, fun x hx hn => by
        obtain ⟨X, hxX, hd⟩ := given x hx hn
        exact (hsS x X hxX hn).dsome hd⟩
      have hne : foldD (fun x => (r x).dpart) av.dpart ≠ bot :=
        foldD_some (dsome_dpart hav) fun x hx hn => by
          obtain ⟨X, hxX, hd⟩ := given x hx hn
          exact dsome_dpart ((hrS x X hxX hn).dsome hd)
      rcases foldV_forms av r s with e | e | e
      · rw [e]; exact Below.data hle (fun h => Bool.noConfusion h) (fun e => absurd e hne)
      · rw [e]; exact Below.data hle (fun h => Bool.noConfusion h) (fun e => absurd e hne)
      · by_cases hk : (av.dknown && allKnown r) = true
        · rw [foldV_known hk]
          exact Below.data hle (fun h => Bool.noConfusion h) (fun e => absurd e hne)
        · rw [foldV_some hk hsome]
          exact Below.data hle (fun h => Bool.noConfusion h) (fun e => absurd e hne)
    · rw [foldV_maybe hK hS]
      rcases foldV_forms av r s with e | e | e <;> rw [e]
      · exact below_data_maybe hle _
      · exact below_data_maybe hle _
      · exact below_maybe_maybe hle

theorem needsV_below {av Av : Val D} {r R : D → Val D} (ha : Below av Av)
    (hr : ∀ x, Below (r x) (R x)) : Below (needsV av r) (needsV Av R) :=
  below_maybe_maybe (foldNeeds_mono (fun x => (hr x).dpart.1) ha.dpart.1)

theorem absent_someOf : ∀ {v : Val D}, v.absent → (someOf v).absent
  | .data _ _, h => h
  | .alt _ _, h => ⟨absent_someOf h.1, absent_someOf h.2⟩
  | .maybe _, h => (absent_opt _).mpr (absent_someOf h)
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim
  | .some _, h => h.elim

/-- Something of a bounded type is bounded by something of the bound. -/
theorem someOf_below {s S : Val D} (h : Below s S) : Below (someOf s) (someOf S) := by
  induction h with
  | data h₁ _ h₃ => exact Below.data h₁ (fun hk => Bool.noConfusion hk) h₃
  | pair _ _ iha ihb => exact mkPair_below iha ihb
  | box _ ih => exact mkBox_below ih
  | alt _ _ iha ihb => exact Below.alt iha ihb
  | maybe _ ih => exact below_opt_opt ih
  | clo hd hρ _ _ => exact Below.some (Below.clo hd hρ) (fun _ => rfl)
  | cast hg ht hT _ _ => exact Below.some (Below.cast hg ht hT) (fun _ => rfl)
  | arrow ha hb _ _ => exact Below.some (Below.arrow ha hb) (fun _ => rfl)
  | some ht hT _ => exact Below.some (Below.some ht hT) (fun _ => rfl)
  | maybe_none hv => exact below_absent_opt (absent_someOf hv) _
  | maybe_some _ ih => exact below_opt ih

/-- The result type of what is not a function is nothing. -/
theorem res_nothing {t p s : Val D} (hf : t.isFun = false) (h : Res t p s) : s = .nothing := by
  cases h with
  | arrow => simp [Val.isFun] at hf
  | other _ hrun => cases hrun <;> first | rfl | simp [Val.isFun] at hf

theorem res_fun_cases {t T p P s S : Val D} (hT : t.isFun = true → T.isFun = true)
    (h : Res t p s) (h' : Res T P S) : T.isFun = true ∨ (s = .nothing ∧ S = .nothing) := by
  cases hfun : T.isFun with
  | true => exact Or.inl rfl
  | false =>
    have ht : t.isFun = false := by
      cases ht : t.isFun with
      | false => rfl
      | true => rw [hT ht] at hfun; exact Bool.noConfusion hfun
    exact Or.inr ⟨res_nothing ht h, res_nothing hfun h'⟩

/-- Every value bounds itself. -/
theorem below_refl : ∀ v : Val D, Below v v
  | .data _ _ => Below.data (Data.le_refl _) (fun hk => ⟨rfl, hk⟩) (fun h => h)
  | .pair a b => Below.pair (below_refl a) (below_refl b)
  | .box a => Below.box (below_refl a)
  | .alt a b => Below.alt (below_refl a) (below_refl b)
  | .maybe a => Below.maybe (below_refl a)
  | .clo d _ ρ => Below.clo (below_refl d) (below_refl ρ)
  | .cast g t => Below.cast (below_refl g) (below_refl t) id
  | .arrow a b => Below.arrow (below_refl a) (below_refl b)
  | .some t => Below.some (below_refl t) id

/-! ## Bounded inputs give bounded results -/

mutual
  /-- In a bounding environment, the result bounds the result [28.3]. -/
  theorem Eval.bounded {e : Term D} {ρ Γ r R : Val D} (hρ : Below ρ Γ) (h : Eval e ρ r)
      (h' : Eval e Γ R) : Below r R :=
    match e, ρ, Γ, r, R, hρ, h, h' with
    | _, _, _, _, _, hρ, .var i _, .var _ _ => lookup_below hρ i
    | _, _, _, _, _, _, .const _ _, .const _ _ =>
      Below.data (Data.le_refl _) (fun _ => ⟨rfl, rfl⟩) (fun h => h)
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
    | _, _, _, _, _, hρ, .fold h₁ h₂ h₃ h₄, .fold h₁' h₂' h₃' h₄' =>
      foldV_below (Eval.bounded hρ h₂ h₂')
        (fun x => Apply.bounded (Eval.bounded hρ h₁ h₁') (below_known x) (h₃ x) (h₃' x))
        (fun x X hx hn => Apply.bounded (Eval.bounded hρ h₁ h₁')
          (below_type hx hn true) (h₃ x) (h₄' X))
        (fun x X hx hn => Apply.bounded (Eval.bounded hρ h₁ h₁')
          (below_type hx hn false) (h₄ x) (h₄' X))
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
          exact below_of_wrap (Below.data (Data.le_refl _) (fun hkk => ⟨rfl, hk hkk⟩) (fun h => h)) hR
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
        | clo_maybe _ _ hbody' =>
          have hps : Below _ _ := below_sure hp (fun hn => not_present_of_absent hn hpres)
          rw [sure_of_present hpres] at hps
          exact below_opt (Eval.bounded (Below.pair hps hρ) hbody hbody')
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
          exact below_opt_opt (Eval.bounded (Below.pair (below_sure hp hn) hρ) hbody hbody')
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
          refine fit_below (Apply.bounded hg hp h₁ h₁') ?_
          rcases res_fun_cases hT h₂ h₂' with hfun | ⟨e₁, e₂⟩
          · exact Res.bounded ht hfun hp h₂ h₂'
          · rw [e₁, e₂]; exact below_nothing
        | other hnf => simp [Val.isFun] at hnf
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, _, .some_none hn, hf, hp => by
      cases hf with
      | some ht hT' =>
        cases h' with
        | some_none _ => exact below_nothing
        | some _ _ => exact below_absent_opt absent_nothing _
        | other hnf => simp [Val.isFun] at hnf
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, _, .some hn hres, hf, hp => by
      cases hf with
      | some ht hT' =>
        cases h' with
        | some_none hn' => exact absurd (hp.absent hn') hn
        | some _ hres' =>
          refine below_opt_opt (someOf_below ?_)
          rcases res_fun_cases hT' hres hres' with hfun | ⟨e₁, e₂⟩
          · exact Res.bounded ht hfun hp hres hres'
          · rw [e₁, e₂]; exact below_nothing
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

theorem Res.bounded' {t T p P s S : Val D} (ht : Below t T)
    (hT : t.isFun = true → T.isFun = true) (hp : Below p P) (h : Res t p s) (h' : Res T P S) :
    Below s S := by
  rcases res_fun_cases hT h h' with hfun | ⟨e₁, e₂⟩
  · exact Res.bounded ht hfun hp h h'
  · rw [e₁, e₂]; exact below_nothing

/-! ## Every function runs on every parameter -/

theorem run_any : ∀ (f p : Val D), ∃ r, Run f p r
  | .clo d e ρ, p => by
    rcases Classical.em p.absent with hn | hn
    · exact ⟨_, Run.clo_none hn⟩
    · rcases Classical.em p.present with hp | hp
      · obtain ⟨r, hr⟩ := terminates e (.pair p ρ)
        exact ⟨_, Run.clo hp hr⟩
      · obtain ⟨r, hr⟩ := terminates e (.pair p.sure ρ)
        exact ⟨_, Run.clo_maybe hn hp hr⟩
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
      | some _ => simp [Val.isArrow] at ht
      | data _ _ => simp [Val.isArrow] at ht
      | pair _ _ => simp [Val.isArrow] at ht
      | box _ => simp [Val.isArrow] at ht
      | alt _ _ => simp [Val.isArrow] at ht
      | maybe _ => simp [Val.isArrow] at ht
      | clo _ _ _ => simp [Val.isArrow] at ht
      | cast _ _ => simp [Val.isArrow] at ht
  | .some t, p => by
    rcases Classical.em p.absent with hn | hn
    · exact ⟨_, Run.some_none hn⟩
    · cases ht : t.isArrow with
      | false =>
        obtain ⟨s, hs⟩ := run_any t p
        exact ⟨_, Run.some hn (Res.other ht hs)⟩
      | true =>
        cases t with
        | arrow a b => exact ⟨_, Run.some hn Res.arrow⟩
        | some _ => simp [Val.isArrow] at ht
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
    | some _ => simp [Val.isArrow] at ht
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
  | .some _, _, hf, _ => hf

theorem below_isArrow {t T : Val D} (h : Below t T) : T.isArrow = true → t.isArrow = true := by
  cases h <;> first | exact fun h => h | (intro hf; simp [Val.isArrow] at hf)

theorem dropsRun_isFun {f p : Val D} (h : DropsRun f p) : f.isFun = true := by
  cases h <;> rfl

theorem absent_fns : ∀ {v : Val D}, v.absent → v.fns = []
  | .data _ _, _ => rfl
  | .alt a b, h => by simp [Val.fns, absent_fns (v := a) h.1, absent_fns (v := b) h.2]
  | .maybe a, h => absent_fns (v := a) h
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim
  | .some _, h => h.elim

theorem absent_pairs : ∀ {v : Val D}, v.absent → v.pairs = []
  | .data _ _, _ => rfl
  | .alt a b, h => by simp [Val.pairs, absent_pairs (v := a) h.1, absent_pairs (v := b) h.2]
  | .maybe a, h => absent_pairs (v := a) h
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim
  | .some _, h => h.elim

theorem absent_boxes : ∀ {v : Val D}, v.absent → v.boxes = []
  | .data _ _, _ => rfl
  | .alt a b, h => by simp [Val.boxes, absent_boxes (v := a) h.1, absent_boxes (v := b) h.2]
  | .maybe a, h => absent_boxes (v := a) h
  | .pair _ _, h => h.elim
  | .box _, h => h.elim
  | .clo _ _ _, h => h.elim
  | .cast _ _, h => h.elim
  | .arrow _ _, h => h.elim
  | .some _, h => h.elim

/-- The functions in a value are bounded by functions in what bounds it. -/
theorem fns_below {v V : Val D} (h : Below v V) :
    ∀ g, g ∈ v.fns → ∃ G, G ∈ V.fns ∧ Below g G := by
  induction h with
  | data _ _ => intro g hg; simp [Val.fns] at hg
  | pair _ _ _ _ => intro g hg; simp [Val.fns] at hg
  | box _ _ => intro g hg; simp [Val.fns] at hg
  | alt _ _ iha ihb =>
    intro g hg
    simp only [Val.fns, List.mem_append] at hg ⊢
    rcases hg with hg | hg
    · obtain ⟨G, hG, hb⟩ := iha g hg; exact ⟨G, Or.inl hG, hb⟩
    · obtain ⟨G, hG, hb⟩ := ihb g hg; exact ⟨G, Or.inr hG, hb⟩
  | maybe _ ih => exact ih
  | clo hd hρ _ _ =>
    intro g hg; simp only [Val.fns, List.mem_singleton] at hg ⊢
    exact ⟨_, rfl, hg ▸ Below.clo hd hρ⟩
  | cast hg' ht hT _ _ =>
    intro g hg; simp only [Val.fns, List.mem_singleton] at hg ⊢
    exact ⟨_, rfl, hg ▸ Below.cast hg' ht hT⟩
  | arrow ha hb _ _ =>
    intro g hg; simp only [Val.fns, List.mem_singleton] at hg ⊢
    exact ⟨_, rfl, hg ▸ Below.arrow ha hb⟩
  | some ht hT _ =>
    intro g hg; simp only [Val.fns, List.mem_singleton] at hg ⊢
    exact ⟨_, rfl, hg ▸ Below.some ht hT⟩
  | maybe_none hv => intro g hg; rw [absent_fns hv] at hg; simp at hg
  | maybe_some _ ih => exact ih

/-- The pairs in a value are bounded by pairs in what bounds it. -/
theorem pairs_below {v V : Val D} (h : Below v V) :
    ∀ a b, .pair a b ∈ v.pairs → ∃ A B, .pair A B ∈ V.pairs ∧ Below a A ∧ Below b B := by
  induction h with
  | data _ _ => intro a b hm; simp [Val.pairs] at hm
  | pair ha hb _ _ =>
    intro a b hm; simp only [Val.pairs, List.mem_singleton, Val.pair.injEq] at hm ⊢
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨_, _, ⟨rfl, rfl⟩, ha, hb⟩
  | box _ _ => intro a b hm; simp [Val.pairs] at hm
  | alt _ _ iha ihb =>
    intro a b hm
    simp only [Val.pairs, List.mem_append] at hm ⊢
    rcases hm with hm | hm
    · obtain ⟨A, B, hM, h₁, h₂⟩ := iha a b hm; exact ⟨A, B, Or.inl hM, h₁, h₂⟩
    · obtain ⟨A, B, hM, h₁, h₂⟩ := ihb a b hm; exact ⟨A, B, Or.inr hM, h₁, h₂⟩
  | maybe _ ih => exact ih
  | clo _ _ _ _ => intro a b hm; simp [Val.pairs] at hm
  | cast _ _ _ _ _ => intro a b hm; simp [Val.pairs] at hm
  | arrow _ _ _ _ => intro a b hm; simp [Val.pairs] at hm
  | some _ _ _ => intro a b hm; simp [Val.pairs] at hm
  | maybe_none hv => intro a b hm; rw [absent_pairs hv] at hm; simp at hm
  | maybe_some _ ih => exact ih

/-- The boxes in a value are bounded by boxes in what bounds it. -/
theorem boxes_below {v V : Val D} (h : Below v V) :
    ∀ a, .box a ∈ v.boxes → ∃ A, .box A ∈ V.boxes ∧ Below a A := by
  induction h with
  | data _ _ => intro a hm; simp [Val.boxes] at hm
  | pair _ _ _ _ => intro a hm; simp [Val.boxes] at hm
  | box ha _ =>
    intro a hm; simp only [Val.boxes, List.mem_singleton, Val.box.injEq] at hm ⊢
    subst hm
    exact ⟨_, rfl, ha⟩
  | alt _ _ iha ihb =>
    intro a hm
    simp only [Val.boxes, List.mem_append] at hm ⊢
    rcases hm with hm | hm
    · obtain ⟨A, hM, h₁⟩ := iha a hm; exact ⟨A, Or.inl hM, h₁⟩
    · obtain ⟨A, hM, h₁⟩ := ihb a hm; exact ⟨A, Or.inr hM, h₁⟩
  | maybe _ ih => exact ih
  | clo _ _ _ _ => intro a hm; simp [Val.boxes] at hm
  | cast _ _ _ _ _ => intro a hm; simp [Val.boxes] at hm
  | arrow _ _ _ _ => intro a hm; simp [Val.boxes] at hm
  | some _ _ _ => intro a hm; simp [Val.boxes] at hm
  | maybe_none hv => intro a hm; rw [absent_boxes hv] at hm; simp at hm
  | maybe_some _ ih => exact ih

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
        (Unfit.bounded (Eval.bounded hρ h₂ hT) (Eval.bounded hρ h₁ hV) hl)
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
        (Unfit.bounded (dom_below (below_sure hf hn)) (Eval.bounded hρ h₂ hA) hl)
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
          (Drops.bounded (Below.pair (below_sure hp hn) hρ) hbody)
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, .cast_arg hn hl, hf, hp => by
      cases hf with
      | cast hg ht hT =>
        exact DropsRun.cast_arg (fun hG => hn (hg.absent hG))
          (Unfit.bounded (dom_below (below_sure hg hn)) hp hl)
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
        exact DropsRun.cast_type hna' (DropsRun.bounded ht (hT (dropsRun_isFun h₁)) hp h₁)
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, .cast_result hr hs hl, hf, hp => by
      cases hf with
      | @cast g G t T hg ht hT =>
        obtain ⟨R, hR⟩ := (apply_total G (all_good G) P (all_good P)).1
        obtain ⟨S, hS⟩ := res_any T P
        exact DropsRun.cast_result hR hS
          (Unfit.bounded (Res.bounded' ht hT hp hs hS) (Apply.bounded hg hp hr hR) hl)
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
    | _, _, .some_type hna h₁, hf, hp => by
      cases hf with
      | @some t T ht hT =>
        have hna' : T.isArrow = false := by
          cases hk : T.isArrow with
          | false => rfl
          | true =>
            have h₂ := below_isArrow ht hk
            rw [hna] at h₂
            exact Bool.noConfusion h₂
        exact DropsRun.some_type hna' (DropsRun.bounded ht (hT (dropsRun_isFun h₁)) hp h₁)
      | maybe_none hv => exact hv.elim
      | maybe_some _ => simp [Val.isFun] at hF
  termination_by structural h
  /-- What does not fit in a run does not fit in the check. -/
  theorem Unfit.bounded {t T v V : Val D} (ht : Below t T) (hv : Below v V) (h : Unfit t v) :
      Unfit T V :=
    match t, v, h, ht, hv with
    | _, _, .lost hl, ht, hv => Unfit.lost (lost_below ht hv hl)
    | _, _, .pair hm hs, ht, hv => by
      have hn : ¬ V.absent := fun hV => by
        rw [absent_pairs (hv.absent hV)] at hm; simp at hm
      cases hk : T.known with
      | false => exact Unfit.lost (Or.inr ⟨hn, hk⟩)
      | true =>
        have e := ht.eq_of_known hk
        obtain ⟨A, B, hM, ha, hb⟩ := pairs_below hv _ _ hm
        exact Unfit.pair hM (fun s hs' => UnfitPair.bounded ha hb (hs s (e ▸ hs')))
    | _, _, .box hm hs, ht, hv => by
      have hn : ¬ V.absent := fun hV => by
        rw [absent_boxes (hv.absent hV)] at hm; simp at hm
      cases hk : T.known with
      | false => exact Unfit.lost (Or.inr ⟨hn, hk⟩)
      | true =>
        have e := ht.eq_of_known hk
        obtain ⟨A, hM, ha⟩ := boxes_below hv _ hm
        exact Unfit.box hM (fun s hs' => UnfitBox.bounded ha (hs s (e ▸ hs')))
    | t, v, .fn hne hf, ht, hv => by
      have hnv : ¬ v.absent := fun h => hne (absent_fns h)
      have hn : ¬ V.absent := fun hV => hnv (hv.absent hV)
      cases hk : T.known with
      | false => exact Unfit.lost (Or.inr ⟨hn, hk⟩)
      | true =>
        have e := ht.eq_of_known hk
        have hne' : V.fns ≠ [] := by
          cases hl : v.fns with
          | nil => exact absurd hl hne
          | cons g _ =>
            obtain ⟨G, hG, _⟩ := fns_below hv g (by rw [hl]; exact List.mem_cons_self ..)
            intro h; rw [h] at hG; simp at hG
        exact Unfit.fn hne' (fun f hf' => UnfitFn.bounded hv hnv (hf f (e ▸ hf')))
  termination_by structural h
  theorem UnfitPair.bounded {s a A b B : Val D} (ha : Below a A) (hb : Below b B)
      (h : UnfitPair s a b) : UnfitPair s A B :=
    match s, a, b, h, ha, hb with
    | _, _, _, .fst h₁, ha, _ => UnfitPair.fst (Unfit.bounded (below_refl _) ha h₁)
    | _, _, _, .snd h₁, _, hb => UnfitPair.snd (Unfit.bounded (below_refl _) hb h₁)
  termination_by structural h
  theorem UnfitBox.bounded {s a A : Val D} (ha : Below a A) (h : UnfitBox s a) :
      UnfitBox s A :=
    match s, a, h, ha with
    | _, _, .box h₁, ha => UnfitBox.box (Unfit.bounded (below_refl _) ha h₁)
  termination_by structural h
  theorem UnfitFn.bounded {f v V : Val D} (hv : Below v V) (hn : ¬ v.absent)
      (h : UnfitFn f v) : UnfitFn f V :=
    match f, v, h, hv, hn with
    | _, _, .takes h₁, hv, hn =>
      UnfitFn.takes (Unfit.bounded (dom_below (below_sure hv hn)) (below_refl _) h₁)
    | _, _, .inside hg h₁, hv, _ => by
      obtain ⟨G, hG, hgG⟩ := fns_below hv _ hg
      exact UnfitFn.inside hG (DropsApply.bounded hgG (below_refl _) h₁)
    | _, _, .type hf h₁, _, _ => UnfitFn.type hf h₁
    | f, _, .gives hg ha hr hk hu, hv, _ => by
      obtain ⟨G, hG, hgG⟩ := fns_below hv _ hg
      obtain ⟨R, hR⟩ := (apply_total G (all_good G) (someOf f.dom) (all_good _)).1
      exact UnfitFn.gives hG hR hr hk
        (Unfit.bounded (below_refl _) (Apply.bounded hgG (below_refl _) ha hR) hu)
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

/-- A result that is certainly something in the check is something in the run: with inputs
that are "something within `T`", a check whose result is not "or nothing" shows that the
result exists [28.8]. -/
theorem check_present {e : Term D} {ρ Γ r R : Val D} (hρ : Below ρ Γ) (h : Eval e ρ r)
    (h' : Eval e Γ R) (hR : R.present) : r.present :=
  (Eval.bounded hρ h h').present hR

/-! ## Settled where the function is fitted -/

theorem known_dknown : ∀ {v : Val D}, v.known = true → v.dknown = true
  | .data _ _, h => h
  | .alt a b, h => by
    simp only [Val.known, Bool.and_eq_true] at h
    simp [Val.dknown, known_dknown h.1, known_dknown h.2]
  | .maybe _, h => by simp [Val.known] at h
  | .pair _ _, _ => rfl
  | .box _, _ => rfl
  | .clo _ _ _, _ => rfl
  | .cast _ _, _ => rfl
  | .arrow _ _, _ => rfl
  | .some _, _ => rfl

/-- Functions that fit a function type whose domain is data take every argument within that
domain: the argument of a call is settled where the functions were fitted [28.9]. -/
theorem fit_settles_argument {f v : Val D} {T d : D} (hdom : f.dom = .data T true)
    (hfit : ¬ UnfitFn f v) (hd : le d T) (hne : d ≠ bot) :
    ¬ Unfit v.sure.dom (.data d true) := by
  intro h
  refine hfit (UnfitFn.takes ?_)
  rw [hdom]
  exact Unfit.bounded (below_refl _) (below_type hd hne true) h

/-- A function that fits a function type whose domain is data, restricted to that type, drops
nothing on any argument within the domain, and its result fits the type of the result, when
that type is known where the function is fitted: every call is settled there [28.9]. -/
theorem fit_settles {f g : Val D} {T d : D} (hg : g.isFun = true)
    (hdom : f.dom = .data T true) (hfit : ¬ UnfitFn f g)
    (hknown : ∀ S, Res f (someOf f.dom) S → S.known = true)
    (hd : le d T) (hne : d ≠ bot) : ¬ DropsApply (.cast g f) (.data d true) := by
  have hT : T ≠ bot := fun e => hne (le_bot_eq (e ▸ hd))
  have hsure : g.sure = g := by
    cases g <;> first | rfl | simp [Val.isFun] at hg
  have hfns : g ∈ g.fns := by
    cases g <;> first | exact List.mem_singleton.mpr rfl | simp [Val.isFun] at hg
  have hp : Below (.data d true : Val D) (someOf f.dom) := by
    rw [hdom]; exact below_type hd hne true
  have htakes : ¬ Lost g.dom (.data T false : Val D) := fun hl =>
    hfit (UnfitFn.takes (by rw [hsure, hdom]; exact Unfit.lost hl))
  have hle : le T g.dom.dpart := Classical.byContradiction fun h => htakes (Or.inl h)
  have hk : g.dom.known = true := by
    cases hk : g.dom.known with
    | true => rfl
    | false => exact absurd (Or.inr ⟨hT, hk⟩) htakes
  have hcd : (Val.cast g f).dom = .data T true := by
    show narrow g.dom f.dom = _
    rw [hdom]
    show fitData g.dom T true = _
    rw [fitData_known (by simp [known_dknown hk]), inf_eq_left hle]
  have hfitp : fit (Val.cast g f).dom (.data d true : Val D) = .data d true := by
    rw [hcd]
    show fitData (.data T true) d true = _
    rw [fitData_known rfl]
    show Val.data (inf d T) true = _
    rw [inf_eq_left hd]
  intro h
  cases h with
  | fn _ hrun =>
    rw [hfitp] at hrun
    cases hrun with
    | cast_arg hn hl =>
      exact hfit (UnfitFn.takes (Unfit.bounded (below_refl _) hp hl))
    | cast_fun h₁ => exact hfit (UnfitFn.inside hfns (DropsApply.bounded (below_refl g) hp h₁))
    | cast_type hna h₁ =>
      exact hfit (UnfitFn.type hna (DropsRun.bounded (below_refl f) (dropsRun_isFun h₁) hp h₁))
    | cast_result hr hs hl =>
      obtain ⟨R, hR⟩ := (apply_total g (all_good g) (someOf f.dom) (all_good _)).1
      obtain ⟨S, hS⟩ := res_any f (someOf f.dom)
      exact hfit (UnfitFn.gives hfns hR hS (hknown S hS)
        (Unfit.bounded (Res.bounded' (below_refl f) id hp hs hS)
          (Apply.bounded (below_refl g) hp hr hR) hl))

/-! ## A result type that depends on the argument -/

theorem known_opt (v : Val D) : (opt v).known = false := by
  cases v <;> rfl

/-- An operation on data that is not all known gives a result that is not known. -/
theorem primV_unknown {o : Op D} {x y : Val D} (h : ¬ (x.dknown && y.dknown) = true) :
    (primV o x y).known = false := by
  by_cases hs : o.total ∧ x.dsome ∧ y.dsome
  · rw [primV_some h hs]; rfl
  · rw [primV_maybe h hs]; rfl

/-- The function type `(x :: A) -> R x`, for an operation `R` on data: a relation between the
argument and the result, as a type. -/
def relType (A : D) (R : Op D) (ρ : Val D) : Val D :=
  .clo (.data A true) (.prim R (.var 0) (.var 0)) ρ

theorem not_drops_rel (R : Op D) (d : D) (k : Bool) (ρ : Val D) :
    ¬ Drops (.prim R (.var 0) (.var 0)) (.pair (.data d k) ρ) := by
  intro h
  cases h with
  | part hm h₁ =>
    simp only [Term.parts, List.mem_cons, List.mem_nil_iff, or_false, or_self] at hm
    subst hm
    exact not_drops_var _ _ h₁
  | prim_left hx hl => cases hx; exact hl
  | prim_right hy hl => cases hy; exact hl

/-- What the type `(x :: A) -> R x` gives for something within `A` is not known where a
function is fitted, so the result is settled at the call: any function on `A` that drops
nothing fits it there [28.10]. -/
theorem relation_fits {A c : D} (hA : A ≠ bot) (R : Op D) (ρ ρ' : Val D) :
    ¬ UnfitFn (relType A R ρ') (.clo (.data A true) (.const c) ρ) := by
  have hfit : fit (.data A true) (.data A false : Val D) = .data (inf A A) false :=
    fitData_some (by simp) ⟨rfl, Data.le_refl A⟩
  intro h
  cases h with
  | takes h₁ =>
    rcases unfit_data (t := .data A true) (d := A) (k := false) h₁ with hl | ⟨_, hl⟩
    · exact hl (Data.le_refl A)
    · simp [Val.known] at hl
  | inside hg h₁ =>
    simp only [Val.fns, List.mem_singleton] at hg
    subst hg
    cases h₁ with
    | fn _ hrun =>
      cases hrun with
      | clo _ hb => exact not_drops_const _ _ hb
  | type _ h₁ =>
    cases h₁ with
    | clo _ hb => exact not_drops_rel R _ _ _ hb
  | gives _ _ hr hk _ =>
    cases hr with
    | other _ hrun =>
      cases hrun with
      | clo_none hn => exact hA hn
      | clo _ hbody =>
        cases hbody with
        | prim hx hy =>
          cases hx; cases hy
          have e : primV R (.data A false) (.data A false : Val D) =
              primV R (lookup (.pair (someOf (relType A R ρ').dom) ρ') 0)
                (lookup (.pair (someOf (relType A R ρ').dom) ρ') 0) := rfl
          rw [← e, primV_unknown (by simp [Val.dknown])] at hk
          exact Bool.noConfusion hk
      | clo_maybe _ _ _ =>
        rw [known_opt] at hk
        exact Bool.noConfusion hk
      | other hnf => simp [relType, Val.isFun] at hnf

/-- At the call the argument is known, and so is the type of the result: given `d`, a function
whose result is `c`, restricted to `(x :: A) -> R x`, drops something exactly when `c` is not
within `R d`. A relation between values is checked as a type [28.10]. -/
theorem relation_at_call {A d c : D} (hd : le d A) (hne : d ≠ bot) (R : Op D) (ρ ρ' : Val D) :
    DropsApply (.cast (.clo (.data A true) (.const c) ρ) (relType A R ρ')) (.data d true) ↔
      ¬ le c (R.run d d) := by
  have hdom : (Val.cast (.clo (.data A true) (.const c) ρ) (relType A R ρ')).dom
      = .data A true := by
    show fitData (.data A true) A true = _
    rw [fitData_known rfl]
    show Val.data (inf A A) true = _
    rw [inf_self]
  have hp : fit (.data A true) (.data d true : Val D) = .data d true := by
    show fitData (.data A true) d true = _
    rw [fitData_known rfl]
    show Val.data (inf d A) true = _
    rw [inf_eq_left hd]
  have happly : Apply (.clo (.data A true) (.const c) ρ) (.data d true) (.data c true) :=
    Apply.fn rfl (by
      show Run _ (fit (.data A true) (.data d true)) _
      rw [hp]; exact Run.clo hne (Eval.const c _))
  have hres : Res (relType A R ρ') (.data d true) (.data (R.run d d) true) :=
    Res.other rfl (Run.clo hne (by
      have h := Eval.prim (o := R) (Eval.var 0 (.pair (.data d true) ρ'))
        (Eval.var 0 (.pair (.data d true) ρ'))
      have e : primV R (lookup (.pair (.data d true) ρ') 0) (lookup (.pair (.data d true) ρ') 0)
          = .data (R.run d d) true := primV_known rfl
      rwa [e] at h))
  constructor
  · intro h
    cases h with
    | fn _ hrun =>
      rw [hdom, hp] at hrun
      cases hrun with
      | cast_arg _ hl =>
        rcases unfit_data (t := .data A true) (d := d) (k := true) hl with hl | ⟨_, hl⟩
        · exact absurd hd hl
        · simp [Val.known] at hl
      | cast_fun h₁ =>
        cases h₁ with
        | fn _ hr =>
          cases hr with
          | clo _ hb => exact absurd hb (not_drops_const _ _)
      | cast_type _ h₁ =>
        cases h₁ with
        | clo _ hb => exact absurd hb (not_drops_rel R _ _ _)
      | cast_result hr hs hl =>
        rw [Apply.det hr happly, Res.det hs hres] at hl
        rcases unfit_data hl with hl | ⟨_, hl⟩
        · exact hl
        · simp [Val.known] at hl
  · intro h
    refine DropsApply.fn rfl ?_
    rw [hdom, hp]
    exact DropsRun.cast_result happly hres (Unfit.lost (Or.inl h))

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
      rcases unfit_data (d := T) (k := false) hl with hl | ⟨_, hl⟩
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
theorem identity_runs {d T : D} (h : le d T) (hd : d ≠ bot) :
    ¬ Drops (.app (.lam (.const T) (.var 0)) (.var 0)) (.pair (.data d true) (.nothing : Val D)) :=
  check_sound (Below.pair (below_type h hd true) below_nothing) (identity_checks T .nothing)

end Nagelfluh.Evaluator
