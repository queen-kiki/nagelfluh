import Core.Evaluator

/-!
# Moving levels in the evaluator

Moving a program and its values by the same number of levels changes nothing about the run
(`Eval.shift`) and moves no drop (`drops_shift_iff`). So a program one level up, on values one
level up, gives the result one level up, and drops something exactly when the program does.

Everything the rules use commutes with moving: fitting, what is lost, the data in a value.

SPEC section 26.
-/

namespace Nagelfluh.Evaluator

open Data

variable {D : Type} [Data D]

/-! ## Moving data -/

theorem sh_bot (k : Int) : sh k (bot : D) = bot := by
  apply Data.le_antisymm _ (bot_le _)
  have h := sh_mono k (bot_le (sh (-k) (bot : D)))
  rwa [sh_cancel'] at h

theorem sh_le_iff (k : Int) {a b : D} : le (sh k a) (sh k b) ↔ le a b :=
  ⟨fun h => by have h' := sh_mono (-k) h; rwa [sh_cancel, sh_cancel] at h', sh_mono k⟩

theorem sh_inf (k : Int) (a b : D) : sh k (inf a b) = inf (sh k a) (sh k b) := by
  apply Data.le_antisymm
  · exact le_inf (sh_mono k (inf_le_left a b)) (sh_mono k (inf_le_right a b))
  · have h₁ := sh_mono (-k) (inf_le_left (sh k a) (sh k b))
    have h₂ := sh_mono (-k) (inf_le_right (sh k a) (sh k b))
    rw [sh_cancel] at h₁ h₂
    have h := sh_mono k (le_inf h₁ h₂)
    rwa [sh_cancel'] at h

theorem sh_sup (k : Int) (a b : D) : sh k (sup a b) = sup (sh k a) (sh k b) := by
  apply Data.le_antisymm
  · have h₁ := sh_mono (-k) (le_sup_left (sh k a) (sh k b))
    have h₂ := sh_mono (-k) (le_sup_right (sh k a) (sh k b))
    rw [sh_cancel] at h₁ h₂
    have h := sh_mono k (sup_le h₁ h₂)
    rwa [sh_cancel'] at h
  · exact sup_le (sh_mono k (le_sup_left a b)) (sh_mono k (le_sup_right a b))

theorem sh_eq_bot (k : Int) {d : D} : sh k d = bot ↔ d = bot :=
  ⟨fun h => by have h' := congrArg (sh (-k)) h; rwa [sh_cancel, sh_bot] at h',
    fun h => by rw [h, sh_bot]⟩

/-! ## Moving twice, moving by nothing -/

theorem Op.ext {o o' : Op D} (h : o.run = o'.run) : o = o' := by
  cases o; cases o'; cases h; rfl

theorem Op.moved_moved (j k : Int) (o : Op D) : (o.moved j).moved k = o.moved (j + k) := by
  apply Op.ext
  funext x y
  have h : (-k : Int) + -j = -(j + k) := by omega
  simp only [Op.moved, sh_add, h]

theorem Op.moved_zero (o : Op D) : o.moved 0 = o := by
  apply Op.ext
  funext x y
  simp [Op.moved, sh_zero]

theorem Term.shift_shift (j k : Int) (e : Term D) : (e.shift j).shift k = e.shift (j + k) := by
  induction e with
  | var i => rfl
  | const d => simp [Term.shift, sh_add]
  | prim o a b iha ihb => simp [Term.shift, Op.moved_moved, iha, ihb]
  | moved i e ih => simp [Term.shift, ih]
  | pair a b iha ihb => simp [Term.shift, iha, ihb]
  | fst e ih => simp [Term.shift, ih]
  | snd e ih => simp [Term.shift, ih]
  | box e ih => simp [Term.shift, ih]
  | unbox e ih => simp [Term.shift, ih]
  | sum a b iha ihb => simp [Term.shift, iha, ihb]
  | ascribe a b iha ihb => simp [Term.shift, iha, ihb]
  | define a b iha ihb => simp [Term.shift, iha, ihb]
  | lam a b iha ihb => simp [Term.shift, iha, ihb]
  | arrow a b iha ihb => simp [Term.shift, iha, ihb]
  | app a b iha ihb => simp [Term.shift, iha, ihb]
  | fold a b iha ihb => simp [Term.shift, iha, ihb]

theorem Term.shift_zero (e : Term D) : e.shift 0 = e := by
  induction e with
  | var i => rfl
  | const d => simp [Term.shift, sh_zero]
  | prim o a b iha ihb => simp [Term.shift, Op.moved_zero, iha, ihb]
  | moved i e ih => simp [Term.shift, ih]
  | pair a b iha ihb => simp [Term.shift, iha, ihb]
  | fst e ih => simp [Term.shift, ih]
  | snd e ih => simp [Term.shift, ih]
  | box e ih => simp [Term.shift, ih]
  | unbox e ih => simp [Term.shift, ih]
  | sum a b iha ihb => simp [Term.shift, iha, ihb]
  | ascribe a b iha ihb => simp [Term.shift, iha, ihb]
  | define a b iha ihb => simp [Term.shift, iha, ihb]
  | lam a b iha ihb => simp [Term.shift, iha, ihb]
  | arrow a b iha ihb => simp [Term.shift, iha, ihb]
  | app a b iha ihb => simp [Term.shift, iha, ihb]
  | fold a b iha ihb => simp [Term.shift, iha, ihb]

theorem shiftV_shiftV (j k : Int) (v : Val D) : shiftV k (shiftV j v) = shiftV (j + k) v := by
  induction v with
  | data d m => simp [shiftV, sh_add]
  | pair a b iha ihb => simp [shiftV, iha, ihb]
  | box a ih => simp [shiftV, ih]
  | alt a b iha ihb => simp [shiftV, iha, ihb]
  | maybe a ih => simp [shiftV, ih]
  | clo d e ρ ihd ihρ => simp [shiftV, ihd, ihρ, Term.shift_shift]
  | cast g t ihg iht => simp [shiftV, ihg, iht]
  | arrow a b iha ihb => simp [shiftV, iha, ihb]
  | some t ih => simp [shiftV, ih]

theorem shiftV_zero (v : Val D) : shiftV 0 v = v := by
  induction v with
  | data d m => simp [shiftV, sh_zero]
  | pair a b iha ihb => simp [shiftV, iha, ihb]
  | box a ih => simp [shiftV, ih]
  | alt a b iha ihb => simp [shiftV, iha, ihb]
  | maybe a ih => simp [shiftV, ih]
  | clo d e ρ ihd ihρ => simp [shiftV, ihd, ihρ, Term.shift_zero]
  | cast g t ihg iht => simp [shiftV, ihg, iht]
  | arrow a b iha ihb => simp [shiftV, iha, ihb]
  | some t ih => simp [shiftV, ih]

@[simp] theorem shiftV_cancel (k : Int) (v : Val D) : shiftV (-k) (shiftV k v) = v := by
  rw [shiftV_shiftV, Int.add_right_neg, shiftV_zero]

@[simp] theorem shiftV_cancel' (k : Int) (v : Val D) : shiftV k (shiftV (-k) v) = v := by
  rw [shiftV_shiftV, Int.add_left_neg, shiftV_zero]

/-! ## What the rules use commutes with moving -/

@[simp] theorem shiftV_nothing (k : Int) : shiftV k (Val.nothing : Val D) = .nothing := by
  simp [Val.nothing, shiftV, sh_bot]

@[simp] theorem isFun_shiftV (k : Int) (v : Val D) : (shiftV k v).isFun = v.isFun := by
  cases v <;> rfl

@[simp] theorem isArrow_shiftV (k : Int) (v : Val D) : (shiftV k v).isArrow = v.isArrow := by
  cases v <;> rfl

@[simp] theorem known_shiftV (k : Int) (v : Val D) : (shiftV k v).known = v.known := by
  induction v with
  | data d m => rfl
  | maybe a ih => rfl
  | box a ih => exact ih
  | pair a b iha ihb => simp [shiftV, Val.known, iha, ihb]
  | alt a b iha ihb => simp [shiftV, Val.known, iha, ihb]
  | clo d e ρ ihd ihρ => simp [shiftV, Val.known, ihd, ihρ]
  | cast g t ihg iht => simp [shiftV, Val.known, ihg, iht]
  | arrow a b iha ihb => simp [shiftV, Val.known, iha, ihb]
  | some t ih => rfl

theorem absent_shiftV (k : Int) (v : Val D) : (shiftV k v).absent ↔ v.absent := by
  induction v with
  | data d m => exact sh_eq_bot k
  | alt a b iha ihb => exact and_congr iha ihb
  | maybe a ih => exact ih
  | pair a b => exact Iff.rfl
  | box a => exact Iff.rfl
  | clo d e ρ => exact Iff.rfl
  | cast g t => exact Iff.rfl
  | arrow a b => exact Iff.rfl
  | some t => exact Iff.rfl

theorem present_shiftV (k : Int) (v : Val D) : (shiftV k v).present ↔ v.present := by
  induction v with
  | data d m => exact not_congr (sh_eq_bot k)
  | alt a b iha ihb => exact or_congr iha ihb
  | maybe a ih => exact Iff.rfl
  | pair a b => exact Iff.rfl
  | box a => exact Iff.rfl
  | clo d e ρ => exact Iff.rfl
  | cast g t => exact Iff.rfl
  | arrow a b => exact Iff.rfl
  | some t => exact Iff.rfl

theorem dpart_shiftV (k : Int) (v : Val D) : (shiftV k v).dpart = sh k v.dpart := by
  induction v with
  | data d m => rfl
  | alt a b iha ihb => simp [shiftV, Val.dpart, iha, ihb, sh_sup]
  | maybe a ih => exact ih
  | pair a b => exact (sh_bot k).symm
  | box a => exact (sh_bot k).symm
  | clo d e ρ => exact (sh_bot k).symm
  | cast g t => exact (sh_bot k).symm
  | arrow a b => exact (sh_bot k).symm
  | some t => exact (sh_bot k).symm

@[simp] theorem dknown_shiftV (k : Int) (v : Val D) : (shiftV k v).dknown = v.dknown := by
  induction v with
  | alt a b iha ihb => simp [shiftV, Val.dknown, iha, ihb]
  | _ => rfl

theorem opt_shiftV (k : Int) (v : Val D) : opt (shiftV k v) = shiftV k (opt v) := by
  cases v <;> rfl

theorem sure_shiftV (k : Int) (v : Val D) : (shiftV k v).sure = shiftV k v.sure := by
  induction v with
  | maybe a ih => exact ih
  | _ => rfl

theorem fitData_shiftV (k : Int) (t : Val D) (d : D) (m : Bool) :
    fitData (shiftV k t) (sh k d) m = shiftV k (fitData t d m) := by
  have hc : ((shiftV k t).dknown = true ∧ le (sh k d) (shiftV k t).dpart) ↔
      (t.dknown = true ∧ le d t.dpart) := by
    rw [dknown_shiftV, dpart_shiftV, sh_le_iff]
  have hinf : inf (sh k d) (shiftV k t).dpart = sh k (inf d t.dpart) := by
    rw [dpart_shiftV, sh_inf]
  by_cases ha : (m && t.dknown) = true
  · rw [fitData_known ha, fitData_known (by simpa using ha), hinf]; rfl
  · have ha' : ¬ (m && (shiftV k t).dknown) = true := by simpa using ha
    by_cases hb : t.dknown = true ∧ le d t.dpart
    · rw [fitData_some ha hb, fitData_some ha' (hc.mpr hb), hinf]; rfl
    · rw [fitData_maybe ha hb, fitData_maybe ha' (fun h => hb (hc.mp h)), hinf]; rfl

theorem narrow_shiftV (k : Int) (G t : Val D) :
    narrow (shiftV k G) (shiftV k t) = shiftV k (narrow G t) := by
  induction t with
  | data d m => exact fitData_shiftV k G d m
  | alt a b iha ihb => simp only [shiftV, narrow]; rw [iha, ihb]
  | maybe a ih => simp only [shiftV, narrow]; rw [ih, opt_shiftV]
  | _ => rfl

theorem dom_shiftV (k : Int) (v : Val D) : (shiftV k v).dom = shiftV k v.dom := by
  induction v with
  | clo d e ρ => rfl
  | cast g t ihg iht => simp only [shiftV, Val.dom]; rw [ihg, iht, narrow_shiftV]
  | arrow a b => rfl
  | some t ih => exact ih
  | alt a b iha ihb => simp [shiftV, Val.dom, iha, ihb]
  | maybe a ih => simp [shiftV, Val.dom, ih]
  | data d m => exact (shiftV_nothing k).symm
  | pair a b => exact (shiftV_nothing k).symm
  | box a => exact (shiftV_nothing k).symm

theorem fst_shiftV (k : Int) (v : Val D) : (shiftV k v).fst = shiftV k v.fst := by
  induction v with
  | pair a b => rfl
  | alt a b iha ihb => simp [shiftV, Val.fst, iha, ihb]
  | maybe a ih => simp [shiftV, Val.fst, ih, opt_shiftV]
  | data d m => simp [shiftV, Val.fst, sh_bot]
  | box a => exact (shiftV_nothing k).symm
  | clo d e ρ => exact (shiftV_nothing k).symm
  | cast g t => exact (shiftV_nothing k).symm
  | arrow a b => exact (shiftV_nothing k).symm
  | some t => exact (shiftV_nothing k).symm

theorem snd_shiftV (k : Int) (v : Val D) : (shiftV k v).snd = shiftV k v.snd := by
  induction v with
  | pair a b => rfl
  | alt a b iha ihb => simp [shiftV, Val.snd, iha, ihb]
  | maybe a ih => simp [shiftV, Val.snd, ih, opt_shiftV]
  | data d m => simp [shiftV, Val.snd, sh_bot]
  | box a => exact (shiftV_nothing k).symm
  | clo d e ρ => exact (shiftV_nothing k).symm
  | cast g t => exact (shiftV_nothing k).symm
  | arrow a b => exact (shiftV_nothing k).symm
  | some t => exact (shiftV_nothing k).symm

theorem unbox_shiftV (k : Int) (v : Val D) : (shiftV k v).unbox = shiftV k v.unbox := by
  induction v with
  | box a => rfl
  | alt a b iha ihb => simp [shiftV, Val.unbox, iha, ihb]
  | maybe a ih => simp [shiftV, Val.unbox, ih, opt_shiftV]
  | data d m => simp [shiftV, Val.unbox, sh_bot]
  | pair a b => exact (shiftV_nothing k).symm
  | clo d e ρ => exact (shiftV_nothing k).symm
  | cast g t => exact (shiftV_nothing k).symm
  | arrow a b => exact (shiftV_nothing k).symm
  | some t => exact (shiftV_nothing k).symm

theorem lookup_shiftV (k : Int) (ρ : Val D) : ∀ i : Nat,
    lookup (shiftV k ρ) i = shiftV k (lookup ρ i) := by
  induction ρ with
  | pair x ρ _ ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ih i
  | data d m => intro i; exact (shiftV_nothing k).symm
  | box a => intro i; exact (shiftV_nothing k).symm
  | alt a b => intro i; exact (shiftV_nothing k).symm
  | maybe a ih => intro i; simp [shiftV, lookup, ih, opt_shiftV]
  | clo d e ρ => intro i; exact (shiftV_nothing k).symm
  | cast g t => intro i; exact (shiftV_nothing k).symm
  | arrow a b => intro i; exact (shiftV_nothing k).symm
  | some t => intro i; exact (shiftV_nothing k).symm

theorem dsome_shiftV (k : Int) (v : Val D) : (shiftV k v).dsome ↔ v.dsome := by
  induction v with
  | data d m => exact not_congr (sh_eq_bot k)
  | alt a b iha ihb => exact or_congr iha ihb
  | _ => exact Iff.rfl

/-- An operation moved always gives something exactly when the operation does. -/
theorem total_moved (k : Int) (o : Op D) : (o.moved k).total ↔ o.total := by
  constructor
  · intro h a b ha hb hr
    refine h (sh k a) (sh k b) (fun e => ha ((sh_eq_bot k).mp e))
      (fun e => hb ((sh_eq_bot k).mp e)) ?_
    show sh k (o.run (sh (-k) (sh k a)) (sh (-k) (sh k b))) = bot
    rw [sh_cancel, sh_cancel, hr, sh_bot]
  · intro h a b ha hb hr
    exact h (sh (-k) a) (sh (-k) b) (fun e => ha ((sh_eq_bot (-k)).mp e))
      (fun e => hb ((sh_eq_bot (-k)).mp e)) ((sh_eq_bot k).mp hr)

theorem primV_shiftV (k : Int) (o : Op D) (x y : Val D) :
    primV (o.moved k) (shiftV k x) (shiftV k y) = shiftV k (primV o x y) := by
  have hrun : (o.moved k).run (shiftV k x).dpart (shiftV k y).dpart
      = sh k (o.run x.dpart y.dpart) := by
    simp [Op.moved, dpart_shiftV, sh_cancel]
  have hc : ((o.moved k).total ∧ (shiftV k x).dsome ∧ (shiftV k y).dsome) ↔
      (o.total ∧ x.dsome ∧ y.dsome) :=
    and_congr (total_moved k o) (and_congr (dsome_shiftV k x) (dsome_shiftV k y))
  by_cases ha : (x.dknown && y.dknown) = true
  · rw [primV_known ha, primV_known (by simpa using ha), hrun]; rfl
  · have ha' : ¬ ((shiftV k x).dknown && (shiftV k y).dknown) = true := by simpa using ha
    by_cases hb : o.total ∧ x.dsome ∧ y.dsome
    · rw [primV_some ha hb, primV_some ha' (hc.mpr hb), hrun]; rfl
    · rw [primV_maybe ha hb, primV_maybe ha' (fun h => hb (hc.mp h)), hrun]; rfl

theorem mkPair_shiftV (k : Int) (x y : Val D) :
    mkPair (shiftV k x) (shiftV k y) = shiftV k (mkPair x y) := by
  rcases Classical.em (x.absent ∨ y.absent) with h | h
  · rw [mkPair_none h, shiftV_nothing,
      mkPair_none (h.imp (absent_shiftV k x).mpr (absent_shiftV k y).mpr)]
  · have h' : ¬ ((shiftV k x).absent ∨ (shiftV k y).absent) :=
      fun hs => h (hs.imp (absent_shiftV k x).mp (absent_shiftV k y).mp)
    rcases Classical.em (x.present ∧ y.present) with hp | hp
    · rw [mkPair_some hp.1 hp.2,
        mkPair_some ((present_shiftV k x).mpr hp.1) ((present_shiftV k y).mpr hp.2)]
      rfl
    · have hp' : ¬ ((shiftV k x).present ∧ (shiftV k y).present) :=
        fun hs => hp ⟨(present_shiftV k x).mp hs.1, (present_shiftV k y).mp hs.2⟩
      rw [mkPair_maybe h hp, mkPair_maybe h' hp']
      rfl

theorem mkBox_shiftV (k : Int) (x : Val D) : mkBox (shiftV k x) = shiftV k (mkBox x) := by
  rcases Classical.em x.absent with h | h
  · rw [mkBox_none h, shiftV_nothing, mkBox_none ((absent_shiftV k x).mpr h)]
  · have h' : ¬ (shiftV k x).absent := fun hs => h ((absent_shiftV k x).mp hs)
    rcases Classical.em x.present with hp | hp
    · rw [mkBox_some hp, mkBox_some ((present_shiftV k x).mpr hp)]
      rfl
    · have hp' : ¬ (shiftV k x).present := fun hs => hp ((present_shiftV k x).mp hs)
      rw [mkBox_maybe h hp, mkBox_maybe h' hp']
      rfl

theorem fitPair_shiftV (k : Int) {fa fb fa' fb' : Val D → Val D}
    (ha : ∀ s, fa' (shiftV k s) = shiftV k (fa s)) (hb : ∀ s, fb' (shiftV k s) = shiftV k (fb s))
    (t : Val D) : fitPair (shiftV k t) fa' fb' = shiftV k (fitPair t fa fb) := by
  induction t with
  | pair s t => simp only [shiftV, fitPair]; rw [ha, hb, mkPair_shiftV]
  | alt s t ihs iht => simp [shiftV, fitPair, ihs, iht]
  | maybe s ih => simp [shiftV, fitPair, ih, opt_shiftV]
  | data d m => exact (shiftV_nothing k).symm
  | box a => exact (shiftV_nothing k).symm
  | clo d e ρ => exact (shiftV_nothing k).symm
  | cast g t => exact (shiftV_nothing k).symm
  | arrow a b => exact (shiftV_nothing k).symm
  | some t => exact (shiftV_nothing k).symm

theorem fitBox_shiftV (k : Int) {fa fa' : Val D → Val D}
    (ha : ∀ s, fa' (shiftV k s) = shiftV k (fa s))
    (t : Val D) : fitBox (shiftV k t) fa' = shiftV k (fitBox t fa) := by
  induction t with
  | box s => simp only [shiftV, fitBox]; rw [ha, mkBox_shiftV]
  | alt s t ihs iht => simp [shiftV, fitBox, ihs, iht]
  | maybe s ih => simp [shiftV, fitBox, ih, opt_shiftV]
  | data d m => exact (shiftV_nothing k).symm
  | pair a b => exact (shiftV_nothing k).symm
  | clo d e ρ => exact (shiftV_nothing k).symm
  | cast g t => exact (shiftV_nothing k).symm
  | arrow a b => exact (shiftV_nothing k).symm
  | some t => exact (shiftV_nothing k).symm

theorem mkCast_shiftV (k : Int) (g t : Val D) :
    mkCast (shiftV k g) (shiftV k t) = shiftV k (mkCast g t) := by
  have hd : (Val.cast (shiftV k g) (shiftV k t)).dom = shiftV k (Val.cast g t).dom :=
    dom_shiftV k (.cast g t)
  rcases Classical.em (Val.cast g t).dom.absent with h | h
  · rw [mkCast_none h, mkCast_none (by rw [hd]; exact (absent_shiftV k _).mpr h), shiftV_nothing]
  · rcases Classical.em (Val.cast g t).dom.present with h' | h'
    · rw [mkCast_some h', mkCast_some (by rw [hd]; exact (present_shiftV k _).mpr h')]; rfl
    · rw [mkCast_maybe h h', mkCast_maybe (by rw [hd]; exact fun x => h ((absent_shiftV k _).mp x))
        (by rw [hd]; exact fun x => h' ((present_shiftV k _).mp x))]; rfl

theorem fitFn_shiftV (k : Int) (g t : Val D) :
    fitFn (shiftV k g) (shiftV k t) = shiftV k (fitFn g t) := by
  induction t with
  | clo d e ρ => exact mkCast_shiftV k g (.clo d e ρ)
  | cast f u => exact mkCast_shiftV k g (.cast f u)
  | arrow a b => exact mkCast_shiftV k g (.arrow a b)
  | some t => exact mkCast_shiftV k g (.some t)
  | alt s t ihs iht => simp [shiftV, fitFn, ihs, iht]
  | maybe s ih => simp [shiftV, fitFn, ih, opt_shiftV]
  | data d m => exact (shiftV_nothing k).symm
  | pair a b => exact (shiftV_nothing k).symm
  | box a => exact (shiftV_nothing k).symm

/-- Fitting commutes with moving levels. -/
theorem fit_shiftV (k : Int) (v : Val D) :
    ∀ t : Val D, fit (shiftV k t) (shiftV k v) = shiftV k (fit t v) := by
  induction v with
  | data d m => intro t; exact fitData_shiftV k t d m
  | pair a b iha ihb => intro t; exact fitPair_shiftV k (fun s => iha s) (fun s => ihb s) t
  | box a ih => intro t; exact fitBox_shiftV k (fun s => ih s) t
  | alt a b iha ihb => intro t; simp [shiftV, fit, iha, ihb]
  | maybe a ih => intro t; simp [shiftV, fit, ih, opt_shiftV]
  | clo d e ρ => intro t; exact fitFn_shiftV k (.clo d e ρ) t
  | cast g u => intro t; exact fitFn_shiftV k (.cast g u) t
  | arrow a b => intro t; exact fitFn_shiftV k (.arrow a b) t
  | some u => intro t; exact fitFn_shiftV k (.some u) t

theorem missPair_shiftV (k : Int) {la lb la' lb' : Val D → Prop}
    (ha : ∀ s, la' (shiftV k s) ↔ la s) (hb : ∀ s, lb' (shiftV k s) ↔ lb s)
    (t : Val D) : missPair (shiftV k t) la' lb' ↔ missPair t la lb := by
  induction t with
  | pair s t => exact or_congr (ha s) (hb t)
  | alt s t ihs iht => exact and_congr ihs iht
  | maybe s => exact Iff.rfl
  | data d m => exact Iff.rfl
  | box a => exact Iff.rfl
  | clo d e ρ => exact Iff.rfl
  | cast g t => exact Iff.rfl
  | arrow a b => exact Iff.rfl
  | some t => exact Iff.rfl

theorem missBox_shiftV (k : Int) {la la' : Val D → Prop}
    (ha : ∀ s, la' (shiftV k s) ↔ la s)
    (t : Val D) : missBox (shiftV k t) la' ↔ missBox t la := by
  induction t with
  | box s => exact ha s
  | alt s t ihs iht => exact and_congr ihs iht
  | maybe s => exact Iff.rfl
  | data d m => exact Iff.rfl
  | pair a b => exact Iff.rfl
  | clo d e ρ => exact Iff.rfl
  | cast g t => exact Iff.rfl
  | arrow a b => exact Iff.rfl
  | some t => exact Iff.rfl

theorem missFn_shiftV (k : Int) (t : Val D) : missFn (shiftV k t) ↔ missFn t := by
  induction t with
  | alt s t ihs iht => exact and_congr ihs iht
  | maybe s => exact Iff.rfl
  | data d m => exact Iff.rfl
  | pair a b => exact Iff.rfl
  | box a => exact Iff.rfl
  | clo d e ρ => exact Iff.rfl
  | cast g t => exact Iff.rfl
  | arrow a b => exact Iff.rfl
  | some t => exact Iff.rfl

theorem miss_shiftV (k : Int) (v : Val D) :
    ∀ t : Val D, miss (shiftV k t) (shiftV k v) ↔ miss t v := by
  induction v with
  | data d m =>
    intro t
    show ¬ le (sh k d) (shiftV k t).dpart ↔ ¬ le d t.dpart
    rw [dpart_shiftV, sh_le_iff]
  | pair a b iha ihb => intro t; exact missPair_shiftV k (fun s => iha s) (fun s => ihb s) t
  | box a ih => intro t; exact missBox_shiftV k (fun s => ih s) t
  | alt a b iha ihb => intro t; exact or_congr (iha t) (ihb t)
  | maybe a ih => intro t; exact ih t
  | clo d e ρ => intro t; exact missFn_shiftV k t
  | cast g u => intro t; exact missFn_shiftV k t
  | arrow a b => intro t; exact missFn_shiftV k t
  | some t => intro t; exact missFn_shiftV k t

/-- What fitting loses does not change with the level. -/
theorem lost_shiftV (k : Int) (t v : Val D) : Lost (shiftV k t) (shiftV k v) ↔ Lost t v := by
  unfold Lost
  rw [miss_shiftV, absent_shiftV, known_shiftV]

theorem lostPair_shiftV (k : Int) (v : Val D) : (shiftV k v).lostPair ↔ v.lostPair := by
  induction v with
  | data d m => exact not_congr (sh_eq_bot k)
  | alt a b iha ihb => exact or_congr iha ihb
  | maybe a ih => exact ih
  | pair a b => exact Iff.rfl
  | box a => exact Iff.rfl
  | clo d e ρ => exact Iff.rfl
  | cast g t => exact Iff.rfl
  | arrow a b => exact Iff.rfl
  | some t => exact Iff.rfl

theorem lostBox_shiftV (k : Int) (v : Val D) : (shiftV k v).lostBox ↔ v.lostBox := by
  induction v with
  | data d m => exact not_congr (sh_eq_bot k)
  | alt a b iha ihb => exact or_congr iha ihb
  | maybe a ih => exact ih
  | pair a b => exact Iff.rfl
  | box a => exact Iff.rfl
  | clo d e ρ => exact Iff.rfl
  | cast g t => exact Iff.rfl
  | arrow a b => exact Iff.rfl
  | some t => exact Iff.rfl

theorem lostData_shiftV (k : Int) (v : Val D) : (shiftV k v).lostData ↔ v.lostData := by
  induction v with
  | alt a b iha ihb => exact or_congr iha ihb
  | maybe a ih => exact ih
  | data d m => exact Iff.rfl
  | pair a b => exact Iff.rfl
  | box a => exact Iff.rfl
  | clo d e ρ => exact Iff.rfl
  | cast g t => exact Iff.rfl
  | arrow a b => exact Iff.rfl
  | some t => exact Iff.rfl

theorem lostFun_shiftV (k : Int) (v : Val D) : (shiftV k v).lostFun ↔ v.lostFun := by
  induction v with
  | data d m => exact not_congr (sh_eq_bot k)
  | alt a b iha ihb => exact or_congr iha ihb
  | maybe a ih => exact ih
  | pair a b => exact Iff.rfl
  | box a => exact Iff.rfl
  | clo d e ρ => exact Iff.rfl
  | cast g t => exact Iff.rfl
  | arrow a b => exact Iff.rfl
  | some t => exact Iff.rfl

/-- Something of a type moved is that something moved. -/
theorem someOf_shiftV (k : Int) (s : Val D) : someOf (shiftV k s) = shiftV k (someOf s) := by
  induction s with
  | data d m => rfl
  | pair a b iha ihb => simp only [shiftV, someOf]; rw [iha, ihb, mkPair_shiftV]
  | box a ih => simp only [shiftV, someOf]; rw [ih, mkBox_shiftV]
  | alt a b iha ihb => simp only [shiftV, someOf]; rw [iha, ihb]
  | maybe a ih => simp only [shiftV, someOf]; rw [ih, opt_shiftV]
  | clo d e ρ => rfl
  | cast g t => rfl
  | arrow a b => rfl
  | some t => rfl

theorem fns_shiftV (k : Int) (v : Val D) : (shiftV k v).fns = v.fns.map (shiftV k) := by
  induction v with
  | alt a b iha ihb => simp [shiftV, Val.fns, iha, ihb]
  | maybe a ih => simpa [shiftV, Val.fns] using ih
  | _ => rfl

theorem pairs_shiftV (k : Int) (v : Val D) : (shiftV k v).pairs = v.pairs.map (shiftV k) := by
  induction v with
  | alt a b iha ihb => simp [shiftV, Val.pairs, iha, ihb]
  | maybe a ih => simpa [shiftV, Val.pairs] using ih
  | _ => rfl

theorem boxes_shiftV (k : Int) (v : Val D) : (shiftV k v).boxes = v.boxes.map (shiftV k) := by
  induction v with
  | alt a b iha ihb => simp [shiftV, Val.boxes, iha, ihb]
  | maybe a ih => simpa [shiftV, Val.boxes] using ih
  | _ => rfl

theorem mem_map_shiftV {k : Int} {s : Val D} {l : List (Val D)}
    (h : s ∈ l.map (shiftV k)) : shiftV (-k) s ∈ l := by
  obtain ⟨s₀, h₀, rfl⟩ := List.mem_map.mp h
  rwa [shiftV_cancel]

theorem parts_shift (k : Int) (e : Term D) :
    (e.shift k).parts = e.parts.map (Term.shift k) := by
  cases e <;> rfl

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem allKnown_iff (r : D → Val D) : allKnown r = true ↔ ∀ x, (r x).dknown = true := by
  simp [allKnown]

theorem allKnown_shift (k : Int) (r : D → Val D) :
    allKnown (fun x => shiftV k (r (sh (-k) x))) = allKnown r := by
  apply bool_eq_of_iff
  rw [allKnown_iff, allKnown_iff]
  constructor
  · intro h x
    have hx := h (sh k x)
    rwa [dknown_shiftV, sh_cancel] at hx
  · intro h _
    rw [dknown_shiftV]; exact h _

theorem dpart_shift_fun (k : Int) (r : D → Val D) :
    (fun x => (shiftV k (r (sh (-k) x))).dpart) = fun x => sh k ((r (sh (-k) x)).dpart) :=
  funext fun _ => dpart_shiftV k _

theorem sh_foldD_shift (k : Int) (av : Val D) (r : D → Val D) :
    sh k (foldD (fun x => (r x).dpart) av.dpart)
      = foldD (fun x => (shiftV k (r (sh (-k) x))).dpart) (shiftV k av).dpart := by
  rw [sh_foldD, dpart_shift_fun, dpart_shiftV]

theorem foldSome_shiftV (k : Int) (av : Val D) (r s : D → Val D) :
    foldSome (shiftV k av) (fun x => shiftV k (r (sh (-k) x)))
      (fun x => shiftV k (s (sh (-k) x))) ↔ foldSome av r s := by
  unfold foldSome
  rw [dsome_shiftV, dpart_shift_fun, dpart_shiftV]
  refine and_congr Iff.rfl ⟨fun h x hx hn => ?_, fun h y hy hn => ?_⟩
  · have hy := (sh_foldGiven k (fun x => (r x).dpart) av.dpart (sh k x)).mpr
      (by rw [sh_cancel]; exact hx)
    have := h (sh k x) hy (fun e => hn ((sh_eq_bot k).mp e))
    rwa [dsome_shiftV, sh_cancel] at this
  · rw [dsome_shiftV]
    exact h _ ((sh_foldGiven k _ _ y).mp hy) (fun e => hn ((sh_eq_bot (-k)).mp e))

theorem foldV_shiftV (k : Int) (av : Val D) (r s : D → Val D) :
    shiftV k (foldV av r s) = foldV (shiftV k av) (fun x => shiftV k (r (sh (-k) x)))
      (fun x => shiftV k (s (sh (-k) x))) := by
  have hk : ((shiftV k av).dknown && allKnown fun x => shiftV k (r (sh (-k) x)))
      = (av.dknown && allKnown r) := by
    rw [dknown_shiftV, allKnown_shift]
  by_cases ha : (av.dknown && allKnown r) = true
  · rw [foldV_known ha, foldV_known (by rw [hk]; exact ha), ← sh_foldD_shift]; rfl
  · have ha' : ¬ ((shiftV k av).dknown && allKnown fun x => shiftV k (r (sh (-k) x))) = true := by
      rw [hk]; exact ha
    by_cases hs : foldSome av r s
    · rw [foldV_some ha hs, foldV_some ha' ((foldSome_shiftV k av r s).mpr hs),
        ← sh_foldD_shift]; rfl
    · rw [foldV_maybe ha hs, foldV_maybe ha' (fun h => hs ((foldSome_shiftV k av r s).mp h)),
        ← sh_foldD_shift]; rfl

theorem needsV_shiftV (k : Int) (av : Val D) (r : D → Val D) :
    shiftV k (needsV av r) = needsV (shiftV k av) (fun x => shiftV k (r (sh (-k) x))) := by
  show Val.maybe (Val.data (sh k (foldNeeds _ _)) _) = Val.maybe (Val.data (foldNeeds _ _) _)
  rw [sh_foldNeeds, dpart_shift_fun, dpart_shiftV]

/-- A function asked about every piece of data, moved: the function moved, asked about every
piece of data. -/
theorem apply_all_shift (k : Int) {fv : Val D} {r : D → Val D} {known : Bool}
    (h : ∀ x, Apply (shiftV k fv) (shiftV k (.data (sh (-k) x) known))
      (shiftV k (r (sh (-k) x)))) :
    ∀ x, Apply (shiftV k fv) (.data x known) (shiftV k (r (sh (-k) x))) := by
  intro x
  have hx := h x
  have e : shiftV k (Val.data (sh (-k) x) known) = Val.data x known := by
    simp [shiftV, sh_cancel']
  rwa [e] at hx

/-! ## Running commutes with moving levels -/

mutual
  /-- A term moved `k` levels, in the environment moved `k` levels, has the result moved `k`
  levels. With `k = 1`: running a program one level up gives the lift of its result [26.1]. -/
  theorem Eval.shift (k : Int) {e : Term D} {ρ r : Val D} (h : Eval e ρ r) :
      Eval (e.shift k) (shiftV k ρ) (shiftV k r) :=
    match e, ρ, r, h with
    | _, _, _, .var i ρ => by rw [← lookup_shiftV]; exact Eval.var i _
    | _, _, _, .const d ρ => Eval.const _ _
    | _, _, _, .pair h₁ h₂ => by
      rw [← mkPair_shiftV]; exact Eval.pair (Eval.shift k h₁) (Eval.shift k h₂)
    | _, _, _, .fst h₁ => by rw [← fst_shiftV]; exact Eval.fst (Eval.shift k h₁)
    | _, _, _, .snd h₁ => by rw [← snd_shiftV]; exact Eval.snd (Eval.shift k h₁)
    | _, _, _, .box h₁ => by rw [← mkBox_shiftV]; exact Eval.box (Eval.shift k h₁)
    | _, _, _, .unbox h₁ => by rw [← unbox_shiftV]; exact Eval.unbox (Eval.shift k h₁)
    | _, _, _, .prim h₁ h₂ => by
      rw [← primV_shiftV]; exact Eval.prim (Eval.shift k h₁) (Eval.shift k h₂)
    | _, _, _, .sum h₁ h₂ => Eval.sum (Eval.shift k h₁) (Eval.shift k h₂)
    | _, _, _, .ascribe h₁ h₂ => by
      rw [← fit_shiftV]; exact Eval.ascribe (Eval.shift k h₁) (Eval.shift k h₂)
    | _, _, _, .define h₁ h₂ => Eval.define (Eval.shift k h₁) (Eval.shift k h₂)
    | _, _, _, .lam h₁ => Eval.lam (Eval.shift k h₁)
    | _, _, _, .arrow h₁ h₂ => Eval.arrow (Eval.shift k h₁) (Eval.shift k h₂)
    | _, _, _, .app h₁ h₂ h₃ => Eval.app (Eval.shift k h₁) (Eval.shift k h₂) (Apply.shift k h₃)
    | _, _, _, .fold h₁ h₂ h₃ h₄ => by
      rw [foldV_shiftV]
      exact Eval.fold (Eval.shift k h₁) (Eval.shift k h₂)
        (apply_all_shift k fun x => Apply.shift k (h₃ (sh (-k) x)))
        (apply_all_shift k fun x => Apply.shift k (h₄ (sh (-k) x)))
    | _, _, _, .moved (k := i) (v := v) h₁ => by
      have e : shiftV k (shiftV i v) = shiftV i (shiftV k v) := by
        rw [shiftV_shiftV, shiftV_shiftV, Int.add_comm]
      rw [e]; exact Eval.moved (Eval.shift k h₁)
  termination_by structural h
  theorem Apply.shift (k : Int) {f a r : Val D} (h : Apply f a r) :
      Apply (shiftV k f) (shiftV k a) (shiftV k r) :=
    match f, a, r, h with
    | _, _, _, .fn hf h₁ =>
      Apply.fn (by rw [isFun_shiftV]; exact hf)
        (by rw [dom_shiftV, fit_shiftV]; exact Run.shift k h₁)
    | _, _, _, .alt h₁ h₂ => Apply.alt (Apply.shift k h₁) (Apply.shift k h₂)
    | _, _, _, .maybe h₁ => by rw [← opt_shiftV]; exact Apply.maybe (Apply.shift k h₁)
    | _, _, _, .data (d := d) (k := m) => by
      show Apply (Val.data (sh k d) m) _ (Val.data (sh k bot) m)
      rw [sh_bot]; exact Apply.data
    | _, _, _, .pair => by rw [shiftV_nothing]; exact Apply.pair
    | _, _, _, .box => by rw [shiftV_nothing]; exact Apply.box
  termination_by structural h
  theorem Run.shift (k : Int) {f p r : Val D} (h : Run f p r) :
      Run (shiftV k f) (shiftV k p) (shiftV k r) :=
    match f, p, r, h with
    | _, _, _, .clo_none hp => by
      rw [shiftV_nothing]; exact Run.clo_none ((absent_shiftV k _).mpr hp)
    | _, _, _, .clo hp h₁ => Run.clo ((present_shiftV k _).mpr hp) (Eval.shift k h₁)
    | _, _, _, .clo_maybe hn hp h₁ => by
      rw [← opt_shiftV]
      exact Run.clo_maybe (fun h => hn ((absent_shiftV k _).mp h))
        (fun h => hp ((present_shiftV k _).mp h)) (by rw [sure_shiftV]; exact Eval.shift k h₁)
    | _, _, _, .arrow_none hp => by
      rw [shiftV_nothing]; exact Run.arrow_none ((absent_shiftV k _).mpr hp)
    | _, _, _, .arrow hp => Run.arrow ((present_shiftV k _).mpr hp)
    | _, _, _, .arrow_maybe hn hp => by
      rw [← opt_shiftV]
      exact Run.arrow_maybe (fun h => hn ((absent_shiftV k _).mp h))
        (fun h => hp ((present_shiftV k _).mp h))
    | _, _, _, .cast h₁ h₂ => by
      rw [← fit_shiftV]; exact Run.cast (Apply.shift k h₁) (Res.shift k h₂)
    | _, _, _, .some_none hp => by
      rw [shiftV_nothing]; exact Run.some_none ((absent_shiftV k _).mpr hp)
    | _, _, _, .some hn h₁ => by
      rw [← opt_shiftV, ← someOf_shiftV]
      exact Run.some (fun h => hn ((absent_shiftV k _).mp h)) (Res.shift k h₁)
    | _, _, _, .other h₁ => by
      rw [shiftV_nothing]; exact Run.other (by rw [isFun_shiftV]; exact h₁)
  termination_by structural h
  theorem Res.shift (k : Int) {t p s : Val D} (h : Res t p s) :
      Res (shiftV k t) (shiftV k p) (shiftV k s) :=
    match t, p, s, h with
    | _, _, _, .arrow => Res.arrow
    | _, _, _, .other ht h₁ => Res.other (by rw [isArrow_shiftV]; exact ht) (Run.shift k h₁)
  termination_by structural h
end

theorem shiftV_eq_iff {k : Int} {a b : Val D} : shiftV k a = b ↔ a = shiftV (-k) b :=
  ⟨fun h => by rw [← h, shiftV_cancel], fun h => by rw [h, shiftV_cancel']⟩

/-- Applying moved values, moved back, is applying the values. -/
theorem Apply.unshift {k : Int} {f a r : Val D} (h : Apply (shiftV k f) a r) :
    Apply f (shiftV (-k) a) (shiftV (-k) r) := by
  have h' := Apply.shift (-k) h
  rwa [shiftV_cancel] at h'

theorem Res.unshift {k : Int} {t p s : Val D} (h : Res (shiftV k t) p s) :
    Res t (shiftV (-k) p) (shiftV (-k) s) := by
  have h' := Res.shift (-k) h
  rwa [shiftV_cancel] at h'

/-! ## Moving levels moves no drop -/

mutual
  theorem Drops.shift (k : Int) {e : Term D} {ρ : Val D} (h : Drops e ρ) :
      Drops (e.shift k) (shiftV k ρ) :=
    match e, ρ, h with
    | _, _, .part hm h₁ =>
      Drops.part (by rw [parts_shift]; exact List.mem_map_of_mem hm) (Drops.shift k h₁)
    | _, _, .fst h₁ hl => Drops.fst (Eval.shift k h₁) ((lostPair_shiftV k _).mpr hl)
    | _, _, .snd h₁ hl => Drops.snd (Eval.shift k h₁) ((lostPair_shiftV k _).mpr hl)
    | _, _, .unbox h₁ hl => Drops.unbox (Eval.shift k h₁) ((lostBox_shiftV k _).mpr hl)
    | _, _, .prim_left h₁ hl =>
      Drops.prim_left (Eval.shift k h₁) ((lostData_shiftV k _).mpr hl)
    | _, _, .prim_right h₁ hl =>
      Drops.prim_right (Eval.shift k h₁) ((lostData_shiftV k _).mpr hl)
    | _, _, .ascribe h₁ h₂ hl =>
      Drops.ascribe (Eval.shift k h₁) (Eval.shift k h₂) (Unfit.shift k hl)
    | _, _, .define h₁ h₂ => Drops.define (Eval.shift k h₁) (Drops.shift k h₂)
    | _, _, .app_fun h₁ h₂ hl ha =>
      Drops.app_fun (Eval.shift k h₁) (Eval.shift k h₂) ((lostFun_shiftV k _).mpr hl)
        (fun h => ha ((absent_shiftV k _).mp h))
    | _, _, .app_arg h₁ h₂ hn hl =>
      Drops.app_arg (Eval.shift k h₁) (Eval.shift k h₂)
        (fun h => hn ((absent_shiftV k _).mp h))
        (by rw [sure_shiftV, dom_shiftV]; exact Unfit.shift k hl)
    | _, _, .app_run h₁ h₂ h₃ =>
      Drops.app_run (Eval.shift k h₁) (Eval.shift k h₂) (DropsApply.shift k h₃)
    | _, _, .fold_value h₁ hl =>
      Drops.fold_value (Eval.shift k h₁) ((lostData_shiftV k _).mpr hl)
    | _, _, .fold_fun h₁ h₂ hl ha =>
      Drops.fold_fun (Eval.shift k h₁) (Eval.shift k h₂) ((lostFun_shiftV k _).mpr hl)
        (fun h => ha ((absent_shiftV k _).mp h))
    | _, _, .fold_needs h₁ h₂ h₃ hn hl =>
      Drops.fold_needs (Eval.shift k h₁) (Eval.shift k h₂)
        (apply_all_shift k fun x => Apply.shift k (h₃ (sh (-k) x)))
        (fun h => hn ((absent_shiftV k _).mp h))
        (by rw [sure_shiftV, dom_shiftV, ← needsV_shiftV]; exact (lost_shiftV k _ _).mpr hl)
    | _, _, .fold_handler h₁ hx hd =>
      Drops.fold_handler (Eval.shift k h₁)
        (by rw [dom_shiftV, dpart_shiftV]; exact sh_mono k hx) (DropsApply.shift k hd)
    | _, _, .fold_result h₁ hx ha hl =>
      Drops.fold_result (Eval.shift k h₁)
        (by rw [dom_shiftV, dpart_shiftV]; exact sh_mono k hx) (Apply.shift k ha)
        ((lostData_shiftV k _).mpr hl)
  termination_by structural h
  theorem DropsApply.shift (k : Int) {f a : Val D} (h : DropsApply f a) :
      DropsApply (shiftV k f) (shiftV k a) :=
    match f, a, h with
    | _, _, .fn hf h₁ =>
      DropsApply.fn (by rw [isFun_shiftV]; exact hf)
        (by rw [dom_shiftV, fit_shiftV]; exact DropsRun.shift k h₁)
    | _, _, .alt_left h₁ => DropsApply.alt_left (DropsApply.shift k h₁)
    | _, _, .alt_right h₁ => DropsApply.alt_right (DropsApply.shift k h₁)
    | _, _, .maybe h₁ => DropsApply.maybe (DropsApply.shift k h₁)
  termination_by structural h
  theorem DropsRun.shift (k : Int) {f p : Val D} (h : DropsRun f p) :
      DropsRun (shiftV k f) (shiftV k p) :=
    match f, p, h with
    | _, _, .clo hn h₁ =>
      DropsRun.clo (fun h => hn ((absent_shiftV k _).mp h))
        (by rw [sure_shiftV]; exact Drops.shift k h₁)
    | _, _, .cast_arg hn hl =>
      DropsRun.cast_arg (fun h => hn ((absent_shiftV k _).mp h))
        (by rw [sure_shiftV, dom_shiftV]; exact Unfit.shift k hl)
    | _, _, .cast_fun h₁ => DropsRun.cast_fun (DropsApply.shift k h₁)
    | _, _, .cast_type ht h₁ =>
      DropsRun.cast_type (by rw [isArrow_shiftV]; exact ht) (DropsRun.shift k h₁)
    | _, _, .cast_result h₁ h₂ hl =>
      DropsRun.cast_result (Apply.shift k h₁) (Res.shift k h₂) (Unfit.shift k hl)
    | _, _, .some_type ht h₁ =>
      DropsRun.some_type (by rw [isArrow_shiftV]; exact ht) (DropsRun.shift k h₁)
  termination_by structural h
  theorem Unfit.shift (k : Int) {t v : Val D} (h : Unfit t v) :
      Unfit (shiftV k t) (shiftV k v) :=
    match t, v, h with
    | _, _, .lost hl => Unfit.lost ((lost_shiftV k _ _).mpr hl)
    | _, _, .pair (a := a) (b := b) hm hs =>
      Unfit.pair (a := shiftV k a) (b := shiftV k b)
        (by rw [pairs_shiftV]; exact List.mem_map_of_mem hm)
        (fun s hs' => by
          rw [pairs_shiftV] at hs'
          have h' := UnfitPair.shift k (hs _ (mem_map_shiftV hs'))
          rwa [shiftV_cancel'] at h')
    | _, _, .box (a := a) hm hs =>
      Unfit.box (a := shiftV k a)
        (by rw [boxes_shiftV]; exact List.mem_map_of_mem hm)
        (fun s hs' => by
          rw [boxes_shiftV] at hs'
          have h' := UnfitBox.shift k (hs _ (mem_map_shiftV hs'))
          rwa [shiftV_cancel'] at h')
    | _, _, .fn hn hf =>
      Unfit.fn (by rw [fns_shiftV]; simpa using hn)
        (fun f hf' => by
          rw [fns_shiftV] at hf'
          have h' := UnfitFn.shift k (hf _ (mem_map_shiftV hf'))
          rwa [shiftV_cancel'] at h')
  termination_by structural h
  theorem UnfitPair.shift (k : Int) {s a b : Val D} (h : UnfitPair s a b) :
      UnfitPair (shiftV k s) (shiftV k a) (shiftV k b) :=
    match s, a, b, h with
    | _, _, _, .fst h₁ => UnfitPair.fst (Unfit.shift k h₁)
    | _, _, _, .snd h₁ => UnfitPair.snd (Unfit.shift k h₁)
  termination_by structural h
  theorem UnfitBox.shift (k : Int) {s a : Val D} (h : UnfitBox s a) :
      UnfitBox (shiftV k s) (shiftV k a) :=
    match s, a, h with
    | _, _, .box h₁ => UnfitBox.box (Unfit.shift k h₁)
  termination_by structural h
  theorem UnfitFn.shift (k : Int) {f v : Val D} (h : UnfitFn f v) :
      UnfitFn (shiftV k f) (shiftV k v) :=
    match f, v, h with
    | _, _, .takes h₁ =>
      UnfitFn.takes (by
        rw [sure_shiftV, dom_shiftV, dom_shiftV, someOf_shiftV]; exact Unfit.shift k h₁)
    | _, _, .inside (g := g) hg h₁ =>
      UnfitFn.inside (g := shiftV k g) (by rw [fns_shiftV]; exact List.mem_map_of_mem hg)
        (by rw [dom_shiftV, someOf_shiftV]; exact DropsApply.shift k h₁)
    | _, _, .type hf h₁ =>
      UnfitFn.type (by rw [isArrow_shiftV]; exact hf)
        (by rw [dom_shiftV, someOf_shiftV]; exact DropsRun.shift k h₁)
    | _, _, .gives (g := g) hg ha hr hk hu =>
      UnfitFn.gives (g := shiftV k g) (by rw [fns_shiftV]; exact List.mem_map_of_mem hg)
        (by rw [dom_shiftV, someOf_shiftV]; exact Apply.shift k ha)
        (by rw [dom_shiftV, someOf_shiftV]; exact Res.shift k hr)
        (by rw [known_shiftV]; exact hk) (Unfit.shift k hu)
  termination_by structural h
end

/-- A program moved `k` levels, on values moved `k` levels, drops something exactly when the
program does [26.2]. -/
theorem drops_shift_iff (k : Int) (e : Term D) (ρ : Val D) :
    Drops (e.shift k) (shiftV k ρ) ↔ Drops e ρ := by
  constructor
  · intro h
    have h' := Drops.shift (-k) h
    rwa [Term.shift_shift, Int.add_right_neg, Term.shift_zero, shiftV_cancel] at h'
  · exact Drops.shift k

end Nagelfluh.Evaluator
