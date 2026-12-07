import Core.Check

/-!
# Nothing comes from nowhere

A result that is not certainly something has a reason that can be named. Either the run drops
something, which is a type error, or it has a source of nothing (`Source`):

- a variable holds a value that is not something through and through: an input;
- `!` is written;
- an operation on data, or a fold, gives nothing for what it is given;
- a fit loses nothing and yet gives nothing (`Void`): a function met a function type with which
  it does not certainly share an argument (`void_apart`);
- an argument that fits what the alternatives of a function take together reaches none of them;
- in a check only: a function is given a parameter that may be nothing, a function that may be
  nothing is applied, or some function known only by its type is applied.

`v.whole`: `v` is certainly something. `v.proper`: what `v` holds is something where the rules
rely on it: the sides of a pair, what a box holds, what a function type gives.

`nothing_has_a_source`: a result that is not whole comes from a drop or from a source. With
`check_whole`, a check that drops nothing, has no source and so a whole result shows that
every run it stands for has a result.

SPEC section 29.
-/

namespace Nagelfluh.Evaluator

open Data

variable {D : Type} [Data D]

/-! ## Something, through and through -/

/-- The value is certainly something [29.1]. -/
def Val.whole : Val D → Prop
  | .data d _ => d ≠ bot
  | .pair a b => a.whole ∧ b.whole
  | .box a => a.whole
  | .alt a b => a.whole ∨ b.whole
  | .maybe _ => False
  | _ => True

/-- What the value holds is something where the rules rely on it: the sides of a pair, what a
box holds, the function a restricted function restricts, what a function type gives [29.2]. -/
def Val.proper : Val D → Prop
  | .data _ _ => True
  | .pair a b => a.proper ∧ b.proper ∧ a.whole ∧ b.whole
  | .box a => a.proper ∧ a.whole
  | .alt a b => a.proper ∧ b.proper
  | .maybe _ => True
  | .clo d _ _ => d.proper
  | .cast g t => g.proper ∧ g.whole ∧ t.proper ∧ t.isFun = true
  | .arrow a b => a.proper ∧ b.proper ∧ b.whole
  | .some t => t.proper

theorem whole_present : ∀ {v : Val D}, v.whole → v.present
  | .data _ _, h => h
  | .alt _ _, h => Or.imp whole_present whole_present h
  | .maybe _, h => h
  | .pair _ _, _ => trivial
  | .box _, _ => trivial
  | .clo _ _ _, _ => trivial
  | .cast _ _, _ => trivial
  | .arrow _ _, _ => trivial
  | .some _, _ => trivial

theorem whole_not_absent {v : Val D} (h : v.whole) : ¬ v.absent :=
  fun hn => not_present_of_absent hn (whole_present h)

/-- What is proper and certainly something on the outside is something through and through. -/
theorem proper_present : ∀ {v : Val D}, v.proper → v.present → v.whole
  | .data _ _, _, h => h
  | .alt _ _, hp, h => Or.imp (proper_present hp.1) (proper_present hp.2) h
  | .maybe _, _, h => h
  | .pair _ _, hp, _ => ⟨hp.2.2.1, hp.2.2.2⟩
  | .box _, hp, _ => hp.2
  | .clo _ _ _, _, _ => trivial
  | .cast _ _, _, _ => trivial
  | .arrow _ _, _, _ => trivial
  | .some _, _, _ => trivial

theorem sure_whole {v : Val D} (h : v.whole) : v.sure = v := by
  cases v <;> first | rfl | exact h.elim

theorem proper_opt (v : Val D) : (opt v).proper := by
  cases v <;> trivial

theorem proper_nothing : (Val.nothing : Val D).proper := trivial

theorem mkPair_proper {x y : Val D} (hx : x.proper) (hy : y.proper) : (mkPair x y).proper := by
  rcases Classical.em (x.absent ∨ y.absent) with h | h
  · rw [mkPair_none h]; trivial
  · rcases Classical.em (x.present ∧ y.present) with h' | h'
    · rw [mkPair_some h'.1 h'.2]
      exact ⟨hx, hy, proper_present hx h'.1, proper_present hy h'.2⟩
    · rw [mkPair_maybe h h']; trivial

theorem mkBox_proper {x : Val D} (hx : x.proper) : (mkBox x).proper := by
  rcases Classical.em x.absent with h | h
  · rw [mkBox_none h]; trivial
  · rcases Classical.em x.present with h' | h'
    · rw [mkBox_some h']; exact ⟨hx, proper_present hx h'⟩
    · rw [mkBox_maybe h h']; trivial

theorem fitPair_proper {fa fb : Val D → Val D} (ha : ∀ s, s.proper → (fa s).proper)
    (hb : ∀ s, s.proper → (fb s).proper) : ∀ t : Val D, t.proper → (fitPair t fa fb).proper
  | .pair s₁ s₂, h => mkPair_proper (ha s₁ h.1) (hb s₂ h.2.1)
  | .alt s t, h => ⟨fitPair_proper ha hb s h.1, fitPair_proper ha hb t h.2⟩
  | .maybe _, _ => proper_opt _
  | .data _ _, _ => trivial
  | .box _, _ => trivial
  | .clo _ _ _, _ => trivial
  | .cast _ _, _ => trivial
  | .arrow _ _, _ => trivial
  | .some _, _ => trivial

theorem fitBox_proper {fa : Val D → Val D} (ha : ∀ s, s.proper → (fa s).proper) :
    ∀ t : Val D, t.proper → (fitBox t fa).proper
  | .box s, h => mkBox_proper (ha s h.1)
  | .alt s t, h => ⟨fitBox_proper ha s h.1, fitBox_proper ha t h.2⟩
  | .maybe _, _ => proper_opt _
  | .data _ _, _ => trivial
  | .pair _ _, _ => trivial
  | .clo _ _ _, _ => trivial
  | .cast _ _, _ => trivial
  | .arrow _ _, _ => trivial
  | .some _, _ => trivial

theorem mkCast_proper {g t : Val D} (hg : g.proper) (hw : g.whole) (ht : t.proper)
    (hf : t.isFun = true) : (mkCast g t).proper :=
  mkCast_cases g t Val.proper trivial ⟨hg, hw, ht, hf⟩ trivial

theorem fitFn_proper {g : Val D} (hg : g.proper) (hw : g.whole) :
    ∀ t : Val D, t.proper → (fitFn g t).proper
  | .clo _ _ _, h => mkCast_proper hg hw h rfl
  | .cast _ _, h => mkCast_proper hg hw h rfl
  | .arrow _ _, h => mkCast_proper hg hw h rfl
  | .some _, h => mkCast_proper hg hw h rfl
  | .alt s t, h => ⟨fitFn_proper hg hw s h.1, fitFn_proper hg hw t h.2⟩
  | .maybe _, _ => proper_opt _
  | .data _ _, _ => trivial
  | .pair _ _, _ => trivial
  | .box _, _ => trivial

/-- A proper value fitted at a proper type is proper. -/
theorem fit_proper : ∀ {a : Val D}, a.proper → ∀ {t : Val D}, t.proper → (fit t a).proper
  | .data d k, _, t, _ => fitData_cases t d k Val.proper (fun _ _ => trivial) (fun _ => trivial)
  | .pair _ _, h, t, ht =>
    fitPair_proper (fun _ hs => fit_proper h.1 hs) (fun _ hs => fit_proper h.2.1 hs) t ht
  | .box _, h, t, ht => fitBox_proper (fun _ hs => fit_proper h.1 hs) t ht
  | .alt _ _, h, _, ht => ⟨fit_proper h.1 ht, fit_proper h.2 ht⟩
  | .maybe _, _, _, _ => proper_opt _
  | .clo d e ρ, h, t, ht => fitFn_proper (g := .clo d e ρ) h trivial t ht
  | .cast g u, h, t, ht => fitFn_proper (g := .cast g u) h trivial t ht
  | .arrow a b, h, t, ht => fitFn_proper (g := .arrow a b) h trivial t ht
  | .some u, h, t, ht => fitFn_proper (g := .some u) h trivial t ht

theorem narrow_proper (G : Val D) : ∀ {t : Val D}, t.proper → (narrow G t).proper
  | .data d k, _ => fitData_cases G d k Val.proper (fun _ _ => trivial) (fun _ => trivial)
  | .alt _ _, h => ⟨narrow_proper G h.1, narrow_proper G h.2⟩
  | .maybe _, _ => proper_opt _
  | .pair _ _, h => h
  | .box _, h => h
  | .clo _ _ _, h => h
  | .cast _ _, h => h
  | .arrow _ _, h => h
  | .some _, h => h

/-- What a proper function takes is a proper type. -/
theorem proper_dom : ∀ {f : Val D}, f.proper → f.dom.proper
  | .clo _ _ _, h => h
  | .cast _ _, h => narrow_proper _ (proper_dom h.2.2.1)
  | .arrow _ _, h => h.1
  | .some t, h => proper_dom (f := t) h
  | .alt _ _, h => ⟨proper_dom h.1, proper_dom h.2⟩
  | .maybe _, _ => trivial
  | .data _ _, _ => trivial
  | .pair _ _, _ => trivial
  | .box _, _ => trivial

theorem fst_proper : ∀ {v : Val D}, v.proper → v.fst.proper
  | .pair _ _, h => h.1
  | .alt _ _, h => ⟨fst_proper h.1, fst_proper h.2⟩
  | .maybe _, _ => proper_opt _
  | .data _ _, _ => trivial
  | .box _, _ => trivial
  | .clo _ _ _, _ => trivial
  | .cast _ _, _ => trivial
  | .arrow _ _, _ => trivial
  | .some _, _ => trivial

theorem fst_whole : ∀ {v : Val D}, v.whole → ¬ v.lostPair → v.fst.whole
  | .pair _ _, h, _ => h.1
  | .alt _ _, h, hl =>
    Or.imp (fun h' => fst_whole h' (fun x => hl (Or.inl x)))
      (fun h' => fst_whole h' (fun x => hl (Or.inr x))) h
  | .maybe _, h, _ => h.elim
  | .data _ _, h, hl => (hl h).elim
  | .box _, _, hl => (hl trivial).elim
  | .clo _ _ _, _, hl => (hl trivial).elim
  | .cast _ _, _, hl => (hl trivial).elim
  | .arrow _ _, _, hl => (hl trivial).elim
  | .some _, _, hl => (hl trivial).elim

theorem snd_proper : ∀ {v : Val D}, v.proper → v.snd.proper
  | .pair _ _, h => h.2.1
  | .alt _ _, h => ⟨snd_proper h.1, snd_proper h.2⟩
  | .maybe _, _ => proper_opt _
  | .data _ _, _ => trivial
  | .box _, _ => trivial
  | .clo _ _ _, _ => trivial
  | .cast _ _, _ => trivial
  | .arrow _ _, _ => trivial
  | .some _, _ => trivial

theorem snd_whole : ∀ {v : Val D}, v.whole → ¬ v.lostPair → v.snd.whole
  | .pair _ _, h, _ => h.2
  | .alt _ _, h, hl =>
    Or.imp (fun h' => snd_whole h' (fun x => hl (Or.inl x)))
      (fun h' => snd_whole h' (fun x => hl (Or.inr x))) h
  | .maybe _, h, _ => h.elim
  | .data _ _, h, hl => (hl h).elim
  | .box _, _, hl => (hl trivial).elim
  | .clo _ _ _, _, hl => (hl trivial).elim
  | .cast _ _, _, hl => (hl trivial).elim
  | .arrow _ _, _, hl => (hl trivial).elim
  | .some _, _, hl => (hl trivial).elim

theorem unbox_proper : ∀ {v : Val D}, v.proper → v.unbox.proper
  | .box _, h => h.1
  | .alt _ _, h => ⟨unbox_proper h.1, unbox_proper h.2⟩
  | .maybe _, _ => proper_opt _
  | .data _ _, _ => trivial
  | .pair _ _, _ => trivial
  | .clo _ _ _, _ => trivial
  | .cast _ _, _ => trivial
  | .arrow _ _, _ => trivial
  | .some _, _ => trivial

theorem unbox_whole : ∀ {v : Val D}, v.whole → ¬ v.lostBox → v.unbox.whole
  | .box _, h, _ => h
  | .alt _ _, h, hl =>
    Or.imp (fun h' => unbox_whole h' (fun x => hl (Or.inl x)))
      (fun h' => unbox_whole h' (fun x => hl (Or.inr x))) h
  | .maybe _, h, _ => h.elim
  | .data _ _, h, hl => (hl h).elim
  | .pair _ _, _, hl => (hl trivial).elim
  | .clo _ _ _, _, hl => (hl trivial).elim
  | .cast _ _, _, hl => (hl trivial).elim
  | .arrow _ _, _, hl => (hl trivial).elim
  | .some _, _, hl => (hl trivial).elim

theorem whole_shiftV (k : Int) : ∀ {v : Val D}, v.whole → (shiftV k v).whole
  | .data _ _, h => fun e => h ((sh_eq_bot k).mp e)
  | .pair _ _, h => ⟨whole_shiftV k h.1, whole_shiftV k h.2⟩
  | .box a, h => whole_shiftV k (v := a) h
  | .alt _ _, h => Or.imp (whole_shiftV k) (whole_shiftV k) h
  | .maybe _, h => h
  | .clo _ _ _, _ => trivial
  | .cast _ _, _ => trivial
  | .arrow _ _, _ => trivial
  | .some _, _ => trivial

theorem proper_shiftV (k : Int) : ∀ {v : Val D}, v.proper → (shiftV k v).proper
  | .data _ _, _ => trivial
  | .pair _ _, h =>
    ⟨proper_shiftV k h.1, proper_shiftV k h.2.1, whole_shiftV k h.2.2.1, whole_shiftV k h.2.2.2⟩
  | .box _, h => ⟨proper_shiftV k h.1, whole_shiftV k h.2⟩
  | .alt _ _, h => ⟨proper_shiftV k h.1, proper_shiftV k h.2⟩
  | .maybe _, _ => trivial
  | .clo d _ _, h => proper_shiftV k (v := d) h
  | .cast _ _, h =>
    ⟨proper_shiftV k h.1, whole_shiftV k h.2.1, proper_shiftV k h.2.2.1, by
      rw [isFun_shiftV]; exact h.2.2.2⟩
  | .arrow _ _, h => ⟨proper_shiftV k h.1, proper_shiftV k h.2.1, whole_shiftV k h.2.2⟩
  | .some t, h => proper_shiftV k (v := t) h

/-- What bounds a value that is certainly something is, if certainly something, a witness of
it: a whole result of a check means a whole result of the run [29.3]. -/
theorem Below.whole {v V : Val D} (h : Below v V) : V.whole → v.whole := by
  induction h with
  | data _ _ h₃ => exact fun hA ha => hA (h₃ ha)
  | pair _ _ iha ihb => exact And.imp iha ihb
  | box _ ih => exact ih
  | alt _ _ iha ihb => exact Or.imp iha ihb
  | maybe _ _ => exact fun h => h.elim
  | clo _ _ _ _ => exact fun h => h
  | cast _ _ _ _ _ => exact fun h => h
  | arrow _ _ _ _ => exact fun h => h
  | some _ _ _ => exact fun h => h
  | maybe_none _ => exact fun h => h.elim
  | maybe_some _ _ => exact fun h => h.elim

/-! ## Reaching a function -/

/-- `Fed f a`: the argument `a` reaches a function in `f`: the part of it that fits the domain
of that function is not nothing [29.4]. -/
inductive Fed : Val D → Val D → Prop
  | fn {f a : Val D} : f.isFun = true → ¬ (fit f.dom a).absent → Fed f a
  | alt_left {u v a : Val D} : Fed u a → Fed (.alt u v) a
  | alt_right {u v a : Val D} : Fed v a → Fed (.alt u v) a
  | maybe {u a : Val D} : Fed u a → Fed (.maybe u) a

/-- `Void t v`: fitting `v`, which is something, at `t` loses nothing and yet what comes out is
not certainly something [29.5]. -/
def Void (t v : Val D) : Prop := v.whole ∧ ¬ Lost t v ∧ ¬ (fit t v).whole

theorem fitData_absent_iff (t : Val D) (d : D) (k : Bool) :
    (fitData t d k).absent ↔ inf d t.dpart = bot := by
  rcases fitData_forms t d k with e | e | e <;> rw [e] <;> exact Iff.rfl

theorem inf_bot (a : D) : inf a bot = bot := le_bot_eq (inf_le_right a bot)

theorem sup_eq_bot {a b : D} (ha : a = bot) (hb : b = bot) : sup a b = bot := by
  rw [ha, hb]; exact bot_sup_bot

/-- Nothing takes nothing of anything. -/
theorem fit_nothing : ∀ a : Val D, (fit .nothing a).absent
  | .data d k => (fitData_absent_iff _ d k).mpr (inf_bot d)
  | .alt a b => ⟨fit_nothing a, fit_nothing b⟩
  | .maybe a => (absent_opt _).mpr (fit_nothing a)
  | .pair _ _ => rfl
  | .box _ => rfl
  | .clo _ _ _ => rfl
  | .cast _ _ => rfl
  | .arrow _ _ => rfl
  | .some _ => rfl

/-- What alternatives of types take, one of them takes: `&` distributes over `|`. -/
theorem fit_alt_split (D₁ D₂ : Val D) :
    ∀ a : Val D, ¬ (fit (.alt D₁ D₂) a).absent → ¬ (fit D₁ a).absent ∨ ¬ (fit D₂ a).absent
  | .data d k, h => by
    have h' : inf d (sup D₁.dpart D₂.dpart) ≠ bot := fun e =>
      h ((fitData_absent_iff (.alt D₁ D₂) d k).mpr e)
    rcases Classical.em (inf d D₁.dpart = bot) with e₁ | e₁
    · rcases Classical.em (inf d D₂.dpart = bot) with e₂ | e₂
      · exact absurd (le_bot_eq (by
          have := inf_sup_le d D₁.dpart D₂.dpart
          rwa [sup_eq_bot e₁ e₂] at this)) h'
      · exact Or.inr fun hn => e₂ ((fitData_absent_iff D₂ d k).mp hn)
    · exact Or.inl fun hn => e₁ ((fitData_absent_iff D₁ d k).mp hn)
  | .alt a b, h => by
    have h' : ¬ ((fit (.alt D₁ D₂) a).absent ∧ (fit (.alt D₁ D₂) b).absent) := h
    rcases Classical.not_and_iff_not_or_not.mp h' with ha | hb
    · exact Or.imp (fun x hn => x hn.1) (fun x hn => x hn.1) (fit_alt_split D₁ D₂ a ha)
    · exact Or.imp (fun x hn => x hn.2) (fun x hn => x hn.2) (fit_alt_split D₁ D₂ b hb)
  | .maybe a, h => by
    have h' : ¬ (fit (.alt D₁ D₂) a).absent := fun hn => h ((absent_opt _).mpr hn)
    exact Or.imp (fun x hn => x ((absent_opt _).mp hn)) (fun x hn => x ((absent_opt _).mp hn))
      (fit_alt_split D₁ D₂ a h')
  | .pair _ _, h => Classical.not_and_iff_not_or_not.mp h
  | .box _, h => Classical.not_and_iff_not_or_not.mp h
  | .clo _ _ _, h => Classical.not_and_iff_not_or_not.mp h
  | .cast _ _, h => Classical.not_and_iff_not_or_not.mp h
  | .arrow _ _, h => Classical.not_and_iff_not_or_not.mp h
  | .some _, h => Classical.not_and_iff_not_or_not.mp h

/-- An argument of which something fits what the functions take together reaches one of them. -/
theorem fed_of_fit {a : Val D} : ∀ f : Val D, f.dom.known = true → ¬ (fit f.dom a).absent →
    Fed f a
  | .clo _ _ _, _, h => Fed.fn rfl h
  | .cast _ _, _, h => Fed.fn rfl h
  | .arrow _ _, _, h => Fed.fn rfl h
  | .some _, _, h => Fed.fn rfl h
  | .alt u v, hk, h => by
    have hk' : u.dom.known = true ∧ v.dom.known = true := by
      simpa [Val.dom, Val.known] using hk
    rcases fit_alt_split u.dom v.dom a h with hu | hv
    · exact Fed.alt_left (fed_of_fit u hk'.1 hu)
    · exact Fed.alt_right (fed_of_fit v hk'.2 hv)
  | .maybe _, hk, _ => by simp [Val.dom, Val.known] at hk
  | .data _ _, _, h => (h (fit_nothing a)).elim
  | .pair _ _, _, h => (h (fit_nothing a)).elim
  | .box _, _, h => (h (fit_nothing a)).elim

/-- An argument that is something and fits what the functions take together reaches one of
them, unless the fit, losing nothing, gives nothing [29.6]. -/
theorem fed_or_void {f a : Val D} (hw : f.whole) (ha : a.whole) (hl : ¬ Lost f.sure.dom a) :
    Fed f a ∨ Void f.sure.dom a := by
  rw [sure_whole hw] at hl ⊢
  rcases Classical.em (fit f.dom a).whole with h | h
  · have hk : f.dom.known = true := by
      cases hk : f.dom.known with
      | true => rfl
      | false => exact absurd (Or.inr ⟨whole_not_absent ha, hk⟩) hl
    exact Or.inl (fed_of_fit f hk (whole_not_absent h))
  · exact Or.inr ⟨ha, hl, h⟩

/-! ## A source of nothing -/

mutual
  /-- `Source e ρ`: the run of `e` in `ρ` has a source of nothing [29.7]. -/
  inductive Source : Term D → Val D → Prop
    /-- In a part of the term. -/
    | part {e e' : Term D} {ρ : Val D} : e' ∈ e.parts → Source e' ρ → Source e ρ
    /-- A variable holds what is not something through and through: an input. -/
    | var (i : Nat) (ρ : Val D) : ¬ ((lookup ρ i).whole ∧ (lookup ρ i).proper) →
        Source (.var i) ρ
    /-- `!` is written. -/
    | const (ρ : Val D) : Source (.const bot) ρ
    /-- An operation gives nothing, or may give nothing. -/
    | prim {o : Op D} {a b : Term D} {ρ x y : Val D} :
        Eval a ρ x → Eval b ρ y → ¬ (primV o x y).whole → Source (.prim o a b) ρ
    /-- A fit loses nothing and gives nothing. -/
    | ascribe {e T : Term D} {ρ v t : Val D} :
        Eval e ρ v → Eval T ρ t → Void t v → Source (.ascribe e T) ρ
    | define {v e : Term D} {ρ x : Val D} :
        Eval v ρ x → Source e (.pair x ρ) → Source (.define v e) ρ
    /-- The argument fits what the function takes, and what fits is nothing. -/
    | app_arg {f a : Term D} {ρ fv av : Val D} :
        Eval f ρ fv → Eval a ρ av → Void fv.sure.dom av → Source (.app f a) ρ
    | app {f a : Term D} {ρ fv av : Val D} :
        Eval f ρ fv → Eval a ρ av → SourceApply fv av → Source (.app f a) ρ
    /-- A fold gives nothing, or may give nothing. -/
    | fold {f a : Term D} {ρ fv av : Val D} {r s : D → Val D} :
        Eval f ρ fv → Eval a ρ av → (∀ x, Apply fv (.data x true) (r x)) →
        (∀ x, Apply fv (.data x false) (s x)) →
        ¬ (foldV av r s).whole → Source (.fold f a) ρ
  /-- `SourceApply f a`: applying `f` to `a` has a source of nothing. -/
  inductive SourceApply : Val D → Val D → Prop
    | fn {f a : Val D} : f.isFun = true → SourceRun f (fit f.dom a) → SourceApply f a
    | alt_left {u v a : Val D} : SourceApply u a → SourceApply (.alt u v) a
    | alt_right {u v a : Val D} : SourceApply v a → SourceApply (.alt u v) a
    /-- A function that may be nothing is given an argument that reaches it. -/
    | maybe {u a : Val D} : Fed u a → SourceApply (.maybe u) a
  /-- `SourceRun f p`: the function `f` on the parameter `p` has a source of nothing. -/
  inductive SourceRun : Val D → Val D → Prop
    /-- The parameter may be nothing. -/
    | unsure {f p : Val D} : ¬ p.absent → ¬ p.whole → SourceRun f p
    | clo {d : Val D} {e : Term D} {ρ p : Val D} :
        ¬ p.absent → Source e (.pair p ρ) → SourceRun (.clo d e ρ) p
    | cast_arg {g t p : Val D} : Void g.sure.dom p → SourceRun (.cast g t) p
    | cast_fun {g t p : Val D} : SourceApply g p → SourceRun (.cast g t) p
    | cast_type {g t p : Val D} : t.isArrow = false → SourceRun t p → SourceRun (.cast g t) p
    | cast_result {g t p r s : Val D} :
        Apply g p r → Res t p s → Void s r → SourceRun (.cast g t) p
    /-- Some function known only by its type may give nothing. -/
    | some {t p : Val D} : ¬ p.absent → SourceRun (.some t) p
end

/-! ## The theorem -/

theorem fed_fun {f a : Val D} (hf : f.isFun = true) (h : Fed f a) : ¬ (fit f.dom a).absent := by
  cases h with
  | fn _ hn => exact hn
  | alt_left _ => simp [Val.isFun] at hf
  | alt_right _ => simp [Val.isFun] at hf
  | maybe _ => simp [Val.isFun] at hf

mutual
  /-- A run that drops nothing and has no source of nothing gives a result that is something
  through and through. -/
  theorem Eval.sound {e : Term D} {ρ r : Val D} (h : Eval e ρ r) (hd : ¬ Drops e ρ)
      (hs : ¬ Source e ρ) : r.whole ∧ r.proper :=
    match e, ρ, r, h with
    | _, _, _, .var i ρ => Classical.byContradiction fun hn => hs (Source.var i ρ hn)
    | _, _, _, .const d ρ => by
      refine ⟨fun e => ?_, trivial⟩
      subst e
      exact hs (Source.const ρ)
    | _, _, _, .pair h₁ h₂ => by
      obtain ⟨wx, px⟩ := Eval.sound h₁ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      obtain ⟨wy, py⟩ := Eval.sound h₂ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      rw [mkPair_some (whole_present wx) (whole_present wy)]
      exact ⟨⟨wx, wy⟩, px, py, wx, wy⟩
    | _, _, _, .fst h₁ => by
      obtain ⟨wv, pv⟩ := Eval.sound h₁ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      exact ⟨fst_whole wv (fun hl => hd (Drops.fst h₁ hl)), fst_proper pv⟩
    | _, _, _, .snd h₁ => by
      obtain ⟨wv, pv⟩ := Eval.sound h₁ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      exact ⟨snd_whole wv (fun hl => hd (Drops.snd h₁ hl)), snd_proper pv⟩
    | _, _, _, .box h₁ => by
      obtain ⟨wv, pv⟩ := Eval.sound h₁ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      rw [mkBox_some (whole_present wv)]
      exact ⟨wv, pv, wv⟩
    | _, _, _, .unbox h₁ => by
      obtain ⟨wv, pv⟩ := Eval.sound h₁ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      exact ⟨unbox_whole wv (fun hl => hd (Drops.unbox h₁ hl)), unbox_proper pv⟩
    | _, _, _, .prim (o := o) (x := x) (y := y) h₁ h₂ =>
      ⟨Classical.byContradiction fun hn => hs (Source.prim h₁ h₂ hn),
        primV_cases o x y Val.proper (fun _ _ => trivial) (fun _ => trivial)⟩
    | _, _, _, .sum h₁ h₂ => by
      obtain ⟨wx, px⟩ := Eval.sound h₁ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      obtain ⟨_, py⟩ := Eval.sound h₂ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      exact ⟨Or.inl wx, px, py⟩
    | _, _, _, .ascribe h₁ h₂ => by
      obtain ⟨wv, pv⟩ := Eval.sound h₁ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      obtain ⟨_, pt⟩ := Eval.sound h₂ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      refine ⟨Classical.byContradiction fun hn => hs (Source.ascribe h₁ h₂ ⟨wv, ?_, hn⟩),
        fit_proper pv pt⟩
      exact fun hl => hd (Drops.ascribe h₁ h₂ (Unfit.lost hl))
    | _, _, _, .define h₁ h₂ =>
      Eval.sound h₂ (fun h => hd (Drops.define h₁ h)) (fun h => hs (Source.define h₁ h))
    | _, _, _, .lam h₁ => by
      obtain ⟨_, pd⟩ := Eval.sound h₁ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      exact ⟨trivial, pd⟩
    | _, _, _, .arrow h₁ h₂ => by
      obtain ⟨_, px⟩ := Eval.sound h₁ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      obtain ⟨wy, py⟩ := Eval.sound h₂ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      exact ⟨trivial, px, py, wy⟩
    | _, _, _, .app h₁ h₂ h₃ => by
      obtain ⟨wf, pf⟩ := Eval.sound h₁ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      obtain ⟨wa, pa⟩ := Eval.sound h₂ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      obtain ⟨pr, hfed⟩ := Apply.sound h₃ pf pa (fun h => hd (Drops.app_run h₁ h₂ h))
        (fun h => hs (Source.app h₁ h₂ h))
      have hl : ¬ Lost _ _ := fun hl =>
        hd (Drops.app_arg h₁ h₂ (whole_not_absent wf) (Unfit.lost hl))
      rcases fed_or_void wf wa hl with hfd | hv
      · exact ⟨hfed hfd, pr⟩
      · exact (hs (Source.app_arg h₁ h₂ hv)).elim
    | _, _, _, .fold (av := av) (r := r) (s := s) h₁ h₂ h₃ h₄ =>
      ⟨Classical.byContradiction fun hn => hs (Source.fold h₁ h₂ h₃ h₄ hn),
        foldV_cases av r s Val.proper (fun _ _ => trivial) (fun _ => trivial)⟩
    | _, _, _, .moved (k := k) h₁ => by
      obtain ⟨wv, pv⟩ := Eval.sound h₁ (fun h => hd (Drops.part (by simp [Term.parts]) h))
        (fun h => hs (Source.part (by simp [Term.parts]) h))
      exact ⟨whole_shiftV k wv, proper_shiftV k pv⟩
  termination_by structural h
  /-- Applying a proper function to a proper argument, with no drop and no source of nothing:
  the result is proper, and something when the argument reaches a function. -/
  theorem Apply.sound {f a r : Val D} (h : Apply f a r) (hf : f.proper) (ha : a.proper)
      (hd : ¬ DropsApply f a) (hs : ¬ SourceApply f a) : r.proper ∧ (Fed f a → r.whole) :=
    match f, a, r, h, hf with
    | _, _, _, .fn hfun hrun, hf => by
      obtain ⟨pr, hw⟩ := Run.sound hrun hf hfun (fit_proper ha (proper_dom hf))
        (fun h => hd (DropsApply.fn hfun h)) (fun h => hs (SourceApply.fn hfun h))
      exact ⟨pr, fun hfed => hw (fed_fun hfun hfed)⟩
    | _, _, _, .alt h₁ h₂, hf => by
      obtain ⟨px, hx⟩ := Apply.sound h₁ hf.1 ha (fun h => hd (DropsApply.alt_left h))
        (fun h => hs (SourceApply.alt_left h))
      obtain ⟨py, hy⟩ := Apply.sound h₂ hf.2 ha (fun h => hd (DropsApply.alt_right h))
        (fun h => hs (SourceApply.alt_right h))
      refine ⟨⟨px, py⟩, fun hfed => ?_⟩
      cases hfed with
      | fn hfun _ => simp [Val.isFun] at hfun
      | alt_left hu => exact Or.inl (hx hu)
      | alt_right hv => exact Or.inr (hy hv)
    | _, _, _, .maybe h₁, _ => by
      refine ⟨proper_opt _, fun hfed => ?_⟩
      cases hfed with
      | fn hfun _ => simp [Val.isFun] at hfun
      | maybe hu => exact (hs (SourceApply.maybe hu)).elim
    | _, _, _, .data, _ => by
      refine ⟨trivial, fun hfed => ?_⟩
      cases hfed with
      | fn hfun _ => simp [Val.isFun] at hfun
    | _, _, _, .pair, _ => by
      refine ⟨trivial, fun hfed => ?_⟩
      cases hfed with
      | fn hfun _ => simp [Val.isFun] at hfun
    | _, _, _, .box, _ => by
      refine ⟨trivial, fun hfed => ?_⟩
      cases hfed with
      | fn hfun _ => simp [Val.isFun] at hfun
  termination_by structural h
  /-- A proper function on a proper parameter, with no drop and no source of nothing: the
  result is proper, and something when the parameter is not nothing. -/
  theorem Run.sound {f p r : Val D} (h : Run f p r) (hf : f.proper) (hfun : f.isFun = true)
      (hp : p.proper) (hd : ¬ DropsRun f p) (hs : ¬ SourceRun f p) :
      r.proper ∧ (¬ p.absent → r.whole) :=
    match f, p, r, h, hf, hfun with
    | _, _, _, .clo_none hn, _, _ => ⟨trivial, fun h => (h hn).elim⟩
    | _, _, _, .clo hpres hbody, _, _ => by
      have hn : ¬ _ := fun hn => not_present_of_absent hn hpres
      obtain ⟨wr, pr⟩ := Eval.sound hbody
        (fun h => hd (DropsRun.clo hn (by rw [sure_of_present hpres]; exact h)))
        (fun h => hs (SourceRun.clo hn h))
      exact ⟨pr, fun _ => wr⟩
    | _, _, _, .clo_maybe hn hnp _, _, _ =>
      (hs (SourceRun.unsure hn (fun hw => hnp (whole_present hw)))).elim
    | _, _, _, .arrow_none hn, _, _ => ⟨trivial, fun h => (h hn).elim⟩
    | _, _, _, .arrow _, hf, _ => ⟨hf.2.1, fun _ => hf.2.2⟩
    | _, _, _, .arrow_maybe hn hnp, _, _ =>
      (hs (SourceRun.unsure hn (fun hw => hnp (whole_present hw)))).elim
    | _, _, _, .cast (g := g) (t := t) (p := p) (r := r') (s := s) h₁ h₂, hf, _ => by
      obtain ⟨pg, wg, pt, tfun⟩ := hf
      obtain ⟨pr', hfed⟩ := Apply.sound h₁ pg hp (fun h => hd (DropsRun.cast_fun h))
        (fun h => hs (SourceRun.cast_fun h))
      obtain ⟨ps, _⟩ := Res.sound h₂ pt tfun hp (fun hna h => hd (DropsRun.cast_type hna h))
        (fun hna h => hs (SourceRun.cast_type hna h))
      refine ⟨fit_proper pr' ps, fun hn => ?_⟩
      have wp : p.whole := Classical.byContradiction fun h => hs (SourceRun.unsure hn h)
      have hl : ¬ Lost g.sure.dom p := fun hl =>
        hd (DropsRun.cast_arg (whole_not_absent wg) (Unfit.lost hl))
      have wr' : r'.whole := by
        rcases fed_or_void wg wp hl with hfd | hv
        · exact hfed hfd
        · exact (hs (SourceRun.cast_arg hv)).elim
      refine Classical.byContradiction fun hw =>
        hs (SourceRun.cast_result h₁ h₂ ⟨wr', ?_, hw⟩)
      exact fun hl => hd (DropsRun.cast_result h₁ h₂ (Unfit.lost hl))
    | _, _, _, .some_none hn, _, _ => ⟨trivial, fun h => (h hn).elim⟩
    | _, _, _, .some hn _, _, _ => ⟨proper_opt _, fun _ => (hs (SourceRun.some hn)).elim⟩
    | _, _, _, .other hnf, _, hfun => by
      rw [hfun] at hnf
      exact Bool.noConfusion hnf
  termination_by structural h
  theorem Res.sound {t p s : Val D} (h : Res t p s) (ht : t.proper) (hfun : t.isFun = true)
      (hp : p.proper)
      (hd : t.isArrow = false → ¬ DropsRun t p) (hs : t.isArrow = false → ¬ SourceRun t p) :
      s.proper ∧ (¬ p.absent → s.whole) :=
    match t, p, s, h, ht with
    | _, _, _, .arrow, ht => ⟨ht.2.1, fun _ => ht.2.2⟩
    | _, _, _, .other hna hrun, ht => Run.sound hrun ht hfun hp (hd hna) (hs hna)
  termination_by structural h
end

/-- Nothing comes from nowhere: a result that is not certainly something comes from a drop,
which is a type error, or from a source of nothing [29.8]. -/
theorem nothing_has_a_source {e : Term D} {ρ r : Val D} (h : Eval e ρ r) (hn : ¬ r.whole) :
    Drops e ρ ∨ Source e ρ :=
  Classical.byContradiction fun hc =>
    hn (Eval.sound h (fun hd => hc (Or.inl hd)) (fun hs => hc (Or.inr hs))).1

/-- A check whose result is something through and through shows that every run it stands for
has a result that is: a clean check proves the result exists [29.9]. -/
theorem check_whole {e : Term D} {ρ Γ r R : Val D} (hρ : Below ρ Γ) (h : Eval e ρ r)
    (h' : Eval e Γ R) (hR : R.whole) : r.whole :=
  (Eval.bounded hρ h h').whole hR

/-- So a check that drops nothing and has no source of nothing proves, for every run it stands
for, that the run drops nothing and that its result exists [29.9]. -/
theorem check_proves {e : Term D} {ρ Γ r R : Val D} (hρ : Below ρ Γ) (h : Eval e ρ r)
    (h' : Eval e Γ R) (hd : ¬ Drops e Γ) (hs : ¬ Source e Γ) : ¬ Drops e ρ ∧ r.whole :=
  ⟨check_sound hρ hd, check_whole hρ h h' (Eval.sound h' hd hs).1⟩

/-- A fold of something is something, when the function gives something for something within
every piece it is handed. So such a fold is no source of nothing, in a run and in a check
[29.10]. -/
theorem fold_something {fv av : Val D} {r s : D → Val D}
    (hr : ∀ x, Apply fv (.data x true) (r x)) (hs : ∀ x, Apply fv (.data x false) (s x))
    (ha : av.dsome)
    (hg : ∀ x, foldGiven (fun x => (r x).dpart) av.dpart x → x ≠ bot → (s x).dsome) :
    (foldV av r s).whole := by
  have hne : foldD (fun x => (r x).dpart) av.dpart ≠ bot :=
    foldD_some (dsome_dpart ha) fun x hx hn =>
      dsome_dpart ((Apply.bounded (below_refl fv) (below_type (Data.le_refl x) hn true)
        (hr x) (hs x)).dsome (hg x hx hn))
  by_cases hk : (av.dknown && allKnown r) = true
  · rw [foldV_known hk]; exact hne
  · rw [foldV_some hk ⟨ha, hg⟩]; exact hne

/-! ## Where a fit is void -/

/-- The function `g` meets a function type in `t` with which it does not certainly share an
argument [29.11]. -/
noncomputable def apartFn (g : Val D) : Val D → Prop
  | .clo d e ρ => ¬ (Val.cast g (.clo d e ρ)).dom.present
  | .cast f u => ¬ (Val.cast g (.cast f u)).dom.present
  | .arrow a b => ¬ (Val.cast g (.arrow a b)).dom.present
  | .some u => ¬ (Val.cast g (.some u)).dom.present
  | .alt s t => apartFn g s ∨ apartFn g t
  | _ => False

/-- [29.11] -/
def apartPair : Val D → (Val D → Prop) → (Val D → Prop) → Prop
  | .pair s t, pa, pb => pa s ∨ pb t
  | .alt s t, pa, pb => apartPair s pa pb ∨ apartPair t pa pb
  | _, _, _ => False

/-- [29.11] -/
def apartBox : Val D → (Val D → Prop) → Prop
  | .box s, pa => pa s
  | .alt s t, pa => apartBox s pa ∨ apartBox t pa
  | _, _ => False

/-- `apart t v`: somewhere in `v` a function meets a function type of `t` with which it does
not certainly share an argument [29.11]. -/
noncomputable def apart : Val D → Val D → Prop
  | _, .data _ _ => False
  | t, .pair a b => apartPair t (fun s => apart s a) (fun s => apart s b)
  | t, .box a => apartBox t (fun s => apart s a)
  | t, .alt a b => apart t a ∨ apart t b
  | t, .maybe a => apart t a
  | t, .clo d e ρ => apartFn (.clo d e ρ) t
  | t, .cast g u => apartFn (.cast g u) t
  | t, .arrow a b => apartFn (.arrow a b) t
  | t, .some u => apartFn (.some u) t

theorem mkCast_whole_or_apart (g t : Val D) :
    (mkCast g t).whole ∨ ¬ (Val.cast g t).dom.present := by
  rcases Classical.em (Val.cast g t).dom.present with h | h
  · rw [mkCast_some h]; exact Or.inl trivial
  · exact Or.inr h

theorem fitFn_whole_or_apart (g : Val D) :
    ∀ t : Val D, ¬ missFn t → (fitFn g t).whole ∨ apartFn g t
  | .clo d e ρ, _ => mkCast_whole_or_apart g (.clo d e ρ)
  | .cast f u, _ => mkCast_whole_or_apart g (.cast f u)
  | .arrow a b, _ => mkCast_whole_or_apart g (.arrow a b)
  | .some u, _ => mkCast_whole_or_apart g (.some u)
  | .alt s t, hm => by
    rcases Classical.not_and_iff_not_or_not.mp hm with h | h
    · exact (fitFn_whole_or_apart g s h).elim (fun h => Or.inl (Or.inl h))
        (fun h => Or.inr (Or.inl h))
    · exact (fitFn_whole_or_apart g t h).elim (fun h => Or.inl (Or.inr h))
        (fun h => Or.inr (Or.inr h))
  | .data _ _, hm => (hm trivial).elim
  | .pair _ _, hm => (hm trivial).elim
  | .box _, hm => (hm trivial).elim
  | .maybe _, hm => (hm trivial).elim

theorem fitPair_whole_or_apart {fa fb : Val D → Val D} {la lb pa pb : Val D → Prop}
    (ha : ∀ s, s.known = true → ¬ la s → (fa s).whole ∨ pa s)
    (hb : ∀ s, s.known = true → ¬ lb s → (fb s).whole ∨ pb s) :
    ∀ t : Val D, t.known = true → ¬ missPair t la lb →
      (fitPair t fa fb).whole ∨ apartPair t pa pb
  | .pair s u, hk, hm => by
    simp only [Val.known, Bool.and_eq_true] at hk
    rcases ha s hk.1 (fun h => hm (Or.inl h)) with wa | pa'
    · rcases hb u hk.2 (fun h => hm (Or.inr h)) with wb | pb'
      · left
        show (mkPair (fa s) (fb u)).whole
        rw [mkPair_some (whole_present wa) (whole_present wb)]
        exact ⟨wa, wb⟩
      · exact Or.inr (Or.inr pb')
    · exact Or.inr (Or.inl pa')
  | .alt s u, hk, hm => by
    simp only [Val.known, Bool.and_eq_true] at hk
    rcases Classical.not_and_iff_not_or_not.mp hm with h | h
    · exact (fitPair_whole_or_apart ha hb s hk.1 h).elim (fun h => Or.inl (Or.inl h))
        (fun h => Or.inr (Or.inl h))
    · exact (fitPair_whole_or_apart ha hb u hk.2 h).elim (fun h => Or.inl (Or.inr h))
        (fun h => Or.inr (Or.inr h))
  | .data _ _, _, hm => (hm trivial).elim
  | .box _, _, hm => (hm trivial).elim
  | .maybe _, _, hm => (hm trivial).elim
  | .clo _ _ _, _, hm => (hm trivial).elim
  | .cast _ _, _, hm => (hm trivial).elim
  | .arrow _ _, _, hm => (hm trivial).elim
  | .some _, _, hm => (hm trivial).elim

theorem fitBox_whole_or_apart {fa : Val D → Val D} {la pa : Val D → Prop}
    (ha : ∀ s, s.known = true → ¬ la s → (fa s).whole ∨ pa s) :
    ∀ t : Val D, t.known = true → ¬ missBox t la → (fitBox t fa).whole ∨ apartBox t pa
  | .box s, hk, hm => by
    rcases ha s hk hm with wa | pa'
    · left
      show (mkBox (fa s)).whole
      rw [mkBox_some (whole_present wa)]
      exact wa
    · exact Or.inr pa'
  | .alt s u, hk, hm => by
    simp only [Val.known, Bool.and_eq_true] at hk
    rcases Classical.not_and_iff_not_or_not.mp hm with h | h
    · exact (fitBox_whole_or_apart ha s hk.1 h).elim (fun h => Or.inl (Or.inl h))
        (fun h => Or.inr (Or.inl h))
    · exact (fitBox_whole_or_apart ha u hk.2 h).elim (fun h => Or.inl (Or.inr h))
        (fun h => Or.inr (Or.inr h))
  | .data _ _, _, hm => (hm trivial).elim
  | .pair _ _, _, hm => (hm trivial).elim
  | .maybe _, _, hm => (hm trivial).elim
  | .clo _ _ _, _, hm => (hm trivial).elim
  | .cast _ _, _, hm => (hm trivial).elim
  | .arrow _ _, _, hm => (hm trivial).elim
  | .some _, _, hm => (hm trivial).elim

/-- Something whole, fitted at a known type that takes all of it, is whole, unless a function
in it meets a function type with which it does not certainly share an argument. -/
theorem fit_whole_or_apart : ∀ (v : Val D), v.whole → ∀ (t : Val D), t.known = true →
    ¬ miss t v → (fit t v).whole ∨ apart t v
  | .data d k, hw, t, hk, hm => by
    left
    have hle : le d t.dpart := Classical.byContradiction hm
    have hne : inf d t.dpart ≠ bot := by rw [inf_eq_left hle]; exact hw
    rcases fitData_forms t d k with e | e | e
    · show (fit t (.data d k)).whole; rw [show fit t (.data d k) = fitData t d k from rfl, e]
      exact hne
    · show (fit t (.data d k)).whole; rw [show fit t (.data d k) = fitData t d k from rfl, e]
      exact hne
    · exfalso
      have hsome : fitData t d k = .data (inf d t.dpart) true ∨
          fitData t d k = .data (inf d t.dpart) false := by
        cases k with
        | true => exact Or.inl (fitData_known (by simp [known_dknown hk]))
        | false => exact Or.inr (fitData_some (by simp) ⟨known_dknown hk, hle⟩)
      rcases hsome with e' | e' <;> rw [e'] at e <;> cases e
  | .pair a b, hw, t, hk, hm =>
    fitPair_whole_or_apart (fun s hs h => fit_whole_or_apart a hw.1 s hs h)
      (fun s hs h => fit_whole_or_apart b hw.2 s hs h) t hk hm
  | .box a, hw, t, hk, hm =>
    fitBox_whole_or_apart (fun s hs h => fit_whole_or_apart a hw s hs h) t hk hm
  | .alt a b, hw, t, hk, hm => by
    have hm' : ¬ miss t a ∧ ¬ miss t b := ⟨fun h => hm (Or.inl h), fun h => hm (Or.inr h)⟩
    rcases hw with hw | hw
    · exact (fit_whole_or_apart a hw t hk hm'.1).elim (fun h => Or.inl (Or.inl h))
        (fun h => Or.inr (Or.inl h))
    · exact (fit_whole_or_apart b hw t hk hm'.2).elim (fun h => Or.inl (Or.inr h))
        (fun h => Or.inr (Or.inr h))
  | .maybe _, hw, _, _, _ => hw.elim
  | .clo d e ρ, _, t, _, hm => fitFn_whole_or_apart (.clo d e ρ) t hm
  | .cast g u, _, t, _, hm => fitFn_whole_or_apart (.cast g u) t hm
  | .arrow a b, _, t, _, hm => fitFn_whole_or_apart (.arrow a b) t hm
  | .some u, _, t, _, hm => fitFn_whole_or_apart (.some u) t hm

/-- A fit is void only where a function meets a function type with which it does not certainly
share an argument [29.11]. -/
theorem void_apart {t v : Val D} (h : Void t v) : apart t v := by
  obtain ⟨hw, hl, hn⟩ := h
  have hk : t.known = true := by
    cases hk : t.known with
    | true => rfl
    | false => exact absurd (Or.inr ⟨whole_not_absent hw, hk⟩) hl
  exact (fit_whole_or_apart v hw t hk (fun hm => hl (Or.inl hm))).elim (fun h => absurd h hn) id

end Nagelfluh.Evaluator
