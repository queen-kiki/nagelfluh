import Core.Sets
import Core.Known
import Core.Term
import Core.Arrow

/-!
# A run gives the term's meaning

`Term.lean` says what a term means: a set of tuples, built by the formers of `Value.lean` to
`Fold.lean`. `Evaluator.lean` says how a term is run. This file joins the two, with the sets
of tuples as the data of the evaluator (`Sets.lean`): a run that drops nothing has, as its
result, the meaning of the term.

It is shown for first-order programs: every parameter and every folded value is data. The
terms are those of `Tr`, which also gives the term of `Term.lean` that a term of the evaluator
stands for. `Means v V` says the value `v` of a run means the set `V`:

- data means itself;
- alternatives mean the sum of what they mean;
- a function means the lambda of its domain and its body, and a function restricted to a type
  means what the two share.

SPEC section 31.
-/

namespace Nagelfluh.Evaluator

variable {D : Type} [Data D]

theorem lostData_opt (v : Val D) : (opt v).lostData ↔ v.lostData := by
  cases v <;> exact Iff.rfl

/-- Data fitted at any type is data. -/
theorem fit_lostData : ∀ {v : Val D} {t : Val D}, ¬ v.lostData → ¬ (fit t v).lostData
  | .data d k, t, _ => fitData_cases t d k (fun v => ¬ v.lostData) (fun _ _ h => h) (fun _ h => h)
  | .alt _ _, _, hl => fun h =>
    h.elim (fit_lostData fun h => hl (Or.inl h)) (fit_lostData fun h => hl (Or.inr h))
  | .maybe a, _, hl => fun h => fit_lostData (v := a) hl ((lostData_opt _).mp h)
  | .pair _ _, _, hl => (hl trivial).elim
  | .box _, _, hl => (hl trivial).elim
  | .clo _ _ _, _, hl => (hl trivial).elim
  | .cast _ _, _, hl => (hl trivial).elim
  | .arrow _ _, _, hl => (hl trivial).elim
  | .some _, _, hl => (hl trivial).elim

end Nagelfluh.Evaluator

namespace Nagelfluh

open Evaluator (Val Eval Apply Run Res Drops DropsApply DropsRun fit fitData fitFn mkCast narrow
  lookup primV foldV)

variable {α : Type}

/-- A term of the evaluator, over sets of tuples. -/
abbrev ETerm (α : Type) := Evaluator.Term (Value α)

/-- A value of a run, over sets of tuples. -/
abbrev EVal (α : Type) := Evaluator.Val (Value α)

/-! ## Data among the sets -/

theorem isData_append (u v : Tuple α) : isData (u ++ v) ↔ isData u ∧ isData v := by
  simp only [isData_iff, List.mem_append]
  exact ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

theorem data_tuple {a b : Value α} (ha : a ⊑ anything) (hb : b ⊑ anything) :
    a ⋅ b ⊑ anything := by
  rintro w ⟨u, v, hu, hv, rfl⟩
  exact (isData_append u v).mpr ⟨ha u hu, hb v hv⟩

theorem data_sum {a b : Value α} (ha : a ⊑ anything) (hb : b ⊑ anything) :
    a ⊔ b ⊑ anything :=
  sum_within.mpr ⟨ha, hb⟩

theorem data_meet {a : Value α} (ha : a ⊑ anything) (b : Value α) : a ⊓ b ⊑ anything :=
  within_trans (meet_within_left a b) ha

theorem data_box (l : Option α) {a : Value α} (ha : a ⊑ anything) : box l a ⊑ anything := by
  rintro w ⟨u, hu, rfl⟩
  exact ⟨ha u hu, trivial⟩

theorem nothing_data : (nothing : Value α) ⊑ anything := nothing_within _

/-- Data shares nothing with a function. -/
theorem data_meet_lambda {d : Value α} (hd : d ⊑ anything) (A : Value α)
    (f : Value α → Value α) : d ⊓ lambda A f = nothing := by
  apply within_antisymm _ (nothing_within _)
  intro w hw
  have : (lambda A f ⊓ anything) w := ⟨hw.2, hd w hw.1⟩
  rwa [lambda_meet_anything] at this

/-- Data is not a function: applied, it gives nothing. -/
theorem data_app {d : Value α} (hd : d ⊑ anything) (X : Value α) : app d X = nothing := by
  apply within_antisymm _ (nothing_within _)
  rintro r ⟨β, hw, _⟩
  exact (hd _ hw).1.elim

/-- A function that takes nothing is nothing. -/
theorem lambda_nothing (f : Value α → Value α) : lambda nothing f = nothing := by
  apply within_antisymm _ (nothing_within _)
  rintro _ ⟨β, b, rfl, hne, hβ, _⟩
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil β hne
  exact hβ u hu

theorem sum_meet (a b c : Value α) : (a ⊔ b) ⊓ c = a ⊓ c ⊔ b ⊓ c := by
  rw [meet_comm, meet_sum, meet_comm c a, meet_comm c b]

theorem guarded_meet (P a b : Value α) : guarded P a ⊓ b = guarded P (a ⊓ b) := by
  ext w; exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem guarded_meet_guarded (P a b : Value α) :
    guarded P a ⊓ guarded P b = guarded P (a ⊓ b) := by
  ext w; exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩⟩

theorem guarded_guarded (P a : Value α) : guarded P (guarded P a) = guarded P a := by
  ext w; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-! ## A term under one more binder -/

/-- The term with a new variable `c` that it does not use: the variables from `c` on are one
further out. -/
def Term.raise (c : Nat) : Term α → Term α
  | .var i => .var (if i < c then i else i + 1)
  | .const v => .const v
  | .tuple a b => .tuple (a.raise c) (b.raise c)
  | .sum a b => .sum (a.raise c) (b.raise c)
  | .meet a b => .meet (a.raise c) (b.raise c)
  | .linear L a => .linear L (a.raise c)
  | .define v e => .define (v.raise c) (e.raise (c + 1))
  | .lam A e => .lam (A.raise c) (e.raise (c + 1))
  | .app f a => .app (f.raise c) (a.raise c)
  | .fold f a => .fold (f.raise c) (a.raise c)

/-- The environment with `X` put in as variable `c`. -/
def Env.insert (c : Nat) (X : Value α) (ρ : Env α) : Env α :=
  fun j => if j < c then ρ j else if j = c then X else ρ (j - 1)

theorem Env.cons_insert (Y X : Value α) (ρ : Env α) (c : Nat) :
    Env.cons Y (Env.insert c X ρ) = Env.insert (c + 1) X (Env.cons Y ρ) := by
  funext j
  cases j with
  | zero => simp [Env.cons, Env.insert]
  | succ j =>
    simp only [Env.cons, Env.insert, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff,
      Nat.add_sub_cancel]
    by_cases h₁ : j < c
    · simp [h₁]
    · by_cases h₂ : j = c
      · simp [h₂]
      · have : 0 < j := by omega
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp this)
        simp [h₁, h₂]

theorem Env.insert_zero (X : Value α) (ρ : Env α) : Env.insert 0 X ρ = Env.cons X ρ := by
  funext j
  cases j <;> simp [Env.insert, Env.cons]

/-- A term that does not use a variable has the value it has without it. -/
theorem Term.eval_raise : ∀ (e : Term α) (c : Nat) (X : Value α) (ρ : Env α),
    (e.raise c).eval (Env.insert c X ρ) = e.eval ρ
  | .var i, c, X, ρ => by
    by_cases h : i < c
    · simp [Term.raise, Term.eval, Env.insert, h]
    · have h₁ : ¬ i + 1 < c := by omega
      have h₂ : i + 1 ≠ c := by omega
      simp [Term.raise, Term.eval, Env.insert, h, h₁, h₂]
  | .const _, _, _, _ => rfl
  | .tuple a b, c, X, ρ => by
    simp only [Term.raise, Term.eval]; rw [a.eval_raise c X ρ, b.eval_raise c X ρ]
  | .sum a b, c, X, ρ => by
    simp only [Term.raise, Term.eval]; rw [a.eval_raise c X ρ, b.eval_raise c X ρ]
  | .meet a b, c, X, ρ => by
    simp only [Term.raise, Term.eval]; rw [a.eval_raise c X ρ, b.eval_raise c X ρ]
  | .linear L a, c, X, ρ => by
    simp only [Term.raise, Term.eval]; rw [a.eval_raise c X ρ]
  | .define v e, c, X, ρ => by
    simp only [Term.raise, Term.eval]
    rw [v.eval_raise c X ρ, Env.cons_insert, e.eval_raise (c + 1) X _]
  | .lam A e, c, X, ρ => by
    simp only [Term.raise, Term.eval]
    rw [A.eval_raise c X ρ]
    congr 1
    funext Y
    rw [Env.cons_insert, e.eval_raise (c + 1) X _]
  | .app f a, c, X, ρ => by
    simp only [Term.raise, Term.eval]; rw [f.eval_raise c X ρ, a.eval_raise c X ρ]
  | .fold f a, c, X, ρ => by
    simp only [Term.raise, Term.eval]; rw [f.eval_raise c X ρ, a.eval_raise c X ρ]

/-- `A -> B` as a term: the lambda on `A` whose body is `B`, which does not use the
parameter. -/
theorem Term.eval_arrow (a b : Term α) (ρ : Env α) :
    (Term.lam a (b.raise 0)).eval ρ = arrow (a.eval ρ) (b.eval ρ) := by
  show lambda _ _ = lambda _ _
  congr 1
  funext X
  rw [← Env.insert_zero, b.eval_raise 0 X ρ]

/-! ## A term moved any number of levels -/

/-- The term `n` levels up. -/
def Term.liftedBy : Nat → Term α → Term α
  | 0, e => e
  | n + 1, e => (Term.liftedBy n e).lifted

/-- The term `n` levels down. -/
def Term.loweredBy : Nat → Term α → Term α
  | 0, e => e
  | n + 1, e => (Term.loweredBy n e).lowered

/-- The term moved `k` levels: `lift` or `lower`, as often as `k` says. -/
def Term.movedBy : Int → Term α → Term α
  | .ofNat n, e => Term.liftedBy n e
  | .negSucc n, e => Term.loweredBy (n + 1) e

theorem moved_one (a : Value α) : moved 1 a = lift a := rfl

theorem moved_neg_one (a : Value α) : moved (-1) a = lower a := rfl

theorem Term.eval_liftedBy (e : Term α) (ρ : Env α) :
    ∀ n : Nat, (Term.liftedBy n e).eval ρ = moved (n : Int) (e.eval ρ)
  | 0 => (moved_zero _).symm
  | n + 1 => by
    show ((Term.liftedBy n e).lifted).eval ρ = _
    rw [Term.eval_lifted, Term.eval_liftedBy e ρ n, ← moved_one, moved_moved]
    rfl

theorem Term.eval_loweredBy (e : Term α) (ρ : Env α) :
    ∀ n : Nat, (Term.loweredBy n e).eval ρ = moved (-(n : Int)) (e.eval ρ)
  | 0 => (moved_zero _).symm
  | n + 1 => by
    show ((Term.loweredBy n e).lowered).eval ρ = _
    rw [Term.eval_lowered, Term.eval_loweredBy e ρ n, ← moved_neg_one, moved_moved]
    congr 1
    omega

/-- The term moved `k` levels means its value moved `k` levels. -/
theorem Term.eval_movedBy (e : Term α) (ρ : Env α) :
    ∀ k : Int, (e.movedBy k).eval ρ = moved k (e.eval ρ)
  | .ofNat n => Term.eval_liftedBy e ρ n
  | .negSucc n => by
    show (Term.loweredBy (n + 1) e).eval ρ = _
    rw [Term.eval_loweredBy]
    rfl

theorem data_moved (k : Int) {d : Value α} (hd : d ⊑ anything) : moved k d ⊑ anything :=
  fun w hw => (isData_shiftT (-k) w).mp (hd _ hw)

/-! ## The terms -/

/-- The term has data as its result, whatever it is run on: it is a variable that holds data,
a constant, an operation, alternatives of such terms, such a term ascribed or moved, or a
fold [31.3]. -/
inductive DataTm : List Bool → ETerm α → Prop
  | var {Γ : List Bool} {i : Nat} : Γ[i]? = some true → DataTm Γ (.var i)
  | const {Γ : List Bool} {d : Value α} : DataTm Γ (.const d)
  | prim {Γ : List Bool} {o : Evaluator.Op (Value α)} {a b : ETerm α} : DataTm Γ (.prim o a b)
  | sum {Γ : List Bool} {a b : ETerm α} : DataTm Γ a → DataTm Γ b → DataTm Γ (.sum a b)
  | ascribe {Γ : List Bool} {e T : ETerm α} : DataTm Γ e → DataTm Γ (.ascribe e T)
  | fold {Γ : List Bool} {f a : ETerm α} : DataTm Γ (.fold f a)
  | moved {Γ : List Bool} {k : Int} {e : ETerm α} : DataTm Γ e → DataTm Γ (.moved k e)

/-- `Tr Γ e e'`: the term `e` of the evaluator stands for the term `e'` of `Term.lean`, and is
first-order. `Γ` says which variables hold data; a parameter always does [31.3]. -/
inductive Tr : List Bool → ETerm α → Term α → Prop
  | var {Γ : List Bool} {i : Nat} : i < Γ.length → Tr Γ (.var i) (.var i)
  | const {Γ : List Bool} {d : Value α} : d ⊑ anything → Tr Γ (.const d) (.const d)
  | tuple {Γ : List Bool} {a b : ETerm α} {a' b' : Term α} : Tr Γ a a' → Tr Γ b b' →
      Tr Γ (.prim tupleOp a b) (.tuple a' b')
  | meet {Γ : List Bool} {a b : ETerm α} {a' b' : Term α} : Tr Γ a a' → Tr Γ b b' →
      Tr Γ (.prim meetOp a b) (.meet a' b')
  | join {Γ : List Bool} {a b : ETerm α} {a' b' : Term α} : Tr Γ a a' → Tr Γ b b' →
      Tr Γ (.prim sumOp a b) (.sum a' b')
  | boxed {Γ : List Bool} {l : Option α} {a : ETerm α} {a' : Term α} : Tr Γ a a' →
      Tr Γ (.prim (boxOp l) a a) (.boxed l a')
  | sum {Γ : List Bool} {a b : ETerm α} {a' b' : Term α} : Tr Γ a a' → Tr Γ b b' →
      Tr Γ (.sum a b) (.sum a' b')
  | ascribe {Γ : List Bool} {e T : ETerm α} {e' T' : Term α} : Tr Γ e e' → Tr Γ T T' →
      Tr Γ (.ascribe e T) (.meet e' T')
  | define {Γ : List Bool} {data : Bool} {v e : ETerm α} {v' e' : Term α} :
      (data = true → DataTm Γ v) → Tr Γ v v' → Tr (data :: Γ) e e' →
      Tr Γ (.define v e) (.define v' e')
  | lam {Γ : List Bool} {T e : ETerm α} {T' e' : Term α} : DataTm Γ T → Tr Γ T T' →
      Tr (true :: Γ) e e' → Tr Γ (.lam T e) (.lam T' e')
  | arrow {Γ : List Bool} {a b : ETerm α} {a' b' : Term α} : DataTm Γ a → Tr Γ a a' →
      Tr Γ b b' → Tr Γ (.arrow a b) (.lam a' (b'.raise 0))
  | app {Γ : List Bool} {f a : ETerm α} {f' a' : Term α} : Tr Γ f f' → Tr Γ a a' →
      Tr Γ (.app f a) (.app f' a')
  | fold {Γ : List Bool} {f a : ETerm α} {f' a' : Term α} : Tr Γ f f' → Tr Γ a a' →
      Tr Γ (.fold f a) (.fold f' a')
  | moved {Γ : List Bool} {k : Int} {e : ETerm α} {e' : Term α} : DataTm Γ e → Tr Γ e e' →
      Tr Γ (.moved k e) (e'.movedBy k)

/-! ## What a value means -/

mutual
  /-- `Means v V`: the value `v` of a run means the set of tuples `V` [31.4]. -/
  inductive Means : EVal α → Value α → Prop
    | data {d : Value α} : d ⊑ anything → Means (.data d true) d
    | alt {a b : EVal α} {A B : Value α} : Means a A → Means b B → Means (.alt a b) (A ⊔ B)
    | fn {f : EVal α} {A : Value α} {h : Value α → Value α} : Fn f A h → Means f (lambda A h)
  /-- `Fn f A h`: the function `f` of a run means the lambda with domain `A` and body `h`
  [31.4]. -/
  inductive Fn : EVal α → Value α → (Value α → Value α) → Prop
    | clo {Γ : List Bool} {d ρ : EVal α} {e : ETerm α} {A : Value α} {e' : Term α}
        {ρ' : Env α} : Means d A → ¬ d.lostData → Tr (true :: Γ) e e' → MeansEnv Γ ρ ρ' →
        Fn (.clo d e ρ) A (fun X => e'.eval (Env.cons X ρ'))
    | arrow {a b : EVal α} {A B : Value α} : Means a A → ¬ a.lostData → Means b B →
        Fn (.arrow a b) A (fun _ => B)
    | cast {g t : EVal α} {A P : Value α} {h k : Value α → Value α} : Fn g A h → Fn t P k →
        Fn (.cast g t) (P ⊓ A) (fun X => h X ⊓ k X)
  /-- `MeansEnv Γ ρ ρ'`: the environment `ρ` of a run means the environment `ρ'`, and the
  variables `Γ` marks hold data [31.4]. -/
  inductive MeansEnv : List Bool → EVal α → Env α → Prop
    | nil {ρ' : Env α} : MeansEnv [] .nothing ρ'
    | cons {Γ : List Bool} {data : Bool} {x ρ : EVal α} {X : Value α} {ρ' : Env α} :
        Means x X → (data = true → ¬ x.lostData) → MeansEnv Γ ρ ρ' →
        MeansEnv (data :: Γ) (.pair x ρ) (Env.cons X ρ')
end

theorem means_nothing : Means (Val.nothing : EVal α) nothing := Means.data nothing_data

/-- What is nothing means `!`. -/
theorem means_absent : ∀ {v : EVal α} {V : Value α}, Means v V → v.absent → V = nothing
  | _, _, .data _, h => h
  | _, _, .alt ha hb, h => by rw [means_absent ha h.1, means_absent hb h.2, sum_nothing]
  | _, _, .fn hf, h => by cases hf <;> exact h.elim

/-- Data that is certainly something means a set that holds a tuple. -/
theorem means_present : ∀ {v : EVal α} {V : Value α}, Means v V → ¬ v.lostData → v.present →
    Inhabited V
  | _, _, .data _, _, hp => inhabited_of_ne hp
  | _, _, .alt ha hb, hl, hp => by
    rcases hp with hp | hp
    · obtain ⟨w, hw⟩ := means_present ha (fun h => hl (Or.inl h)) hp
      exact ⟨w, Or.inl hw⟩
    · obtain ⟨w, hw⟩ := means_present hb (fun h => hl (Or.inr h)) hp
      exact ⟨w, Or.inr hw⟩
  | _, _, .fn hf, hl, _ => by cases hf <;> exact (hl trivial).elim

/-- Data means the data in it, and no function. -/
theorem means_data : ∀ {v : EVal α} {V : Value α}, Means v V → ¬ v.lostData →
    V = v.dpart ∧ V ⊑ anything
  | _, _, .data hd, _ => ⟨rfl, hd⟩
  | _, _, .alt ha hb, hl => by
    obtain ⟨ea, da⟩ := means_data ha (fun h => hl (Or.inl h))
    obtain ⟨eb, db⟩ := means_data hb (fun h => hl (Or.inr h))
    exact ⟨by rw [ea, eb]; rfl, data_sum da db⟩
  | _, _, .fn hf, hl => by cases hf <;> exact (hl trivial).elim

theorem means_dknown : ∀ {v : EVal α} {V : Value α}, Means v V → v.dknown = true
  | _, _, .data _ => rfl
  | _, _, .alt ha hb => by simp [Val.dknown, means_dknown ha, means_dknown hb]
  | _, _, .fn hf => by cases hf <;> rfl

/-- Data is nothing or certainly something. -/
theorem means_settled : ∀ {v : EVal α} {V : Value α}, Means v V → ¬ v.lostData →
    v.absent ∨ v.present
  | .data d _, _, .data _, _ => Classical.em (d = nothing)
  | _, _, .alt ha hb, hl => by
    rcases means_settled ha (fun h => hl (Or.inl h)) with h | h
    · rcases means_settled hb (fun h => hl (Or.inr h)) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl h)
  | _, _, .fn hf, hl => by cases hf <;> exact (hl trivial).elim

/-- What data shares with a type is what it shares with the data in the type. -/
theorem data_meet_means {d : Value α} (hd : d ⊑ anything) :
    ∀ {t : EVal α} {T : Value α}, Means t T → d ⊓ T = d ⊓ t.dpart
  | _, _, .data _ => rfl
  | _, _, .alt (A := A) (B := B) ha hb => by
    show d ⊓ (A ⊔ B) = d ⊓ (_ ⊔ _)
    rw [meet_sum, meet_sum, data_meet_means hd ha, data_meet_means hd hb]
  | _, _, .fn hf => by
    rw [data_meet_lambda hd]
    cases hf <;> exact (meet_nothing d).symm

theorem fn_cont : ∀ {f : EVal α} {A : Value α} {h : Value α → Value α}, Fn f A h → Cont h
  | _, _, _, .clo _ _ _ _ => Term.cont_body _ _
  | _, _, _, .arrow _ _ _ => Cont_const _
  | _, _, _, .cast hg ht => Cont_meet (fn_cont hg) (fn_cont ht)

/-- A type narrowed to the data a function takes means what the two share. -/
theorem means_narrow {G : EVal α} {Ag : Value α} (hG : Means G Ag) (hGd : ¬ G.lostData) :
    ∀ {t : EVal α} {P : Value α}, Means t P → ¬ t.lostData →
      Means (narrow G t) (P ⊓ Ag) ∧ ¬ (narrow G t).lostData
  | _, _, .data (d := x) hx, _ => by
    have e : narrow G (.data x true) = .data (x ⊓ G.dpart) true :=
      Evaluator.fitData_known (by simp [means_dknown hG])
    rw [e, (means_data hG hGd).1]
    exact ⟨Means.data (data_meet hx _), fun h => h⟩
  | _, _, .alt ha hb, hl => by
    obtain ⟨ma, da⟩ := means_narrow hG hGd ha (fun h => hl (Or.inl h))
    obtain ⟨mb, db⟩ := means_narrow hG hGd hb (fun h => hl (Or.inr h))
    rw [sum_meet]
    exact ⟨Means.alt ma mb, fun h => h.elim da db⟩
  | _, _, .fn hf, hl => by cases hf <;> exact (hl trivial).elim

/-- What a function takes is data, and means the domain of the lambda. -/
theorem fn_dom : ∀ {f : EVal α} {A : Value α} {h : Value α → Value α}, Fn f A h →
    Means f.dom A ∧ ¬ f.dom.lostData
  | _, _, _, .clo hd hdd _ _ => ⟨hd, hdd⟩
  | _, _, _, .arrow ha had _ => ⟨ha, had⟩
  | _, _, _, .cast hg ht =>
    means_narrow (fn_dom hg).1 (fn_dom hg).2 (fn_dom ht).1 (fn_dom ht).2

theorem fn_isFun {f : EVal α} {A : Value α} {h : Value α → Value α} (hf : Fn f A h) :
    f.isFun = true := by
  cases hf <;> rfl

/-- A function fitted at a type means what the function and the type share. -/
theorem means_fitFn {f : EVal α} {A : Value α} {h : Value α → Value α} (hf : Fn f A h) :
    ∀ {t : EVal α} {T : Value α}, Means t T → Means (fitFn f t) (lambda A h ⊓ T)
  | _, _, .data hd => by
    rw [meet_comm, data_meet_lambda hd]
    exact means_nothing
  | _, _, .alt ha hb => by
    rw [meet_sum]
    exact Means.alt (means_fitFn hf ha) (means_fitFn hf hb)
  | t, _, .fn (A := P) (h := k) hk => by
    have e : fitFn f t = mkCast f t := by cases hk <;> rfl
    have hdom : Means (Val.cast f t).dom (P ⊓ A) ∧ ¬ (Val.cast f t).dom.lostData :=
      fn_dom (Fn.cast hf hk)
    rw [e, lambda_meet_lambda, meet_comm A P]
    rcases means_settled hdom.1 hdom.2 with ha | hp
    · rw [Evaluator.mkCast_none ha, means_absent hdom.1 ha, lambda_nothing]
      exact means_nothing
    · rw [Evaluator.mkCast_some hp]
      exact Means.fn (Fn.cast hf hk)

/-- A value fitted at a type means what the value and the type share [31.5]. -/
theorem means_fit {t : EVal α} {T : Value α} (ht : Means t T) :
    ∀ {v : EVal α} {V : Value α}, Means v V → Means (fit t v) (V ⊓ T)
  | _, _, .data (d := d) hd => by
    have e : fit t (.data d true) = .data (d ⊓ t.dpart) true :=
      Evaluator.fitData_known (by simp [means_dknown ht])
    rw [e, data_meet_means hd ht]
    exact Means.data (data_meet hd _)
  | _, _, .alt ha hb => by
    rw [sum_meet]
    exact Means.alt (means_fit ht ha) (means_fit ht hb)
  | v, _, .fn hf => by
    have e : fit t v = fitFn v t := by cases hf <;> rfl
    rw [e]
    exact means_fitFn hf ht

/-- A function fitted at data is nothing. -/
theorem fitFn_data {f : EVal α} : ∀ {d : EVal α} {A : Value α}, Means d A → ¬ d.lostData →
    ¬ (fitFn f d).lostData
  | _, _, .data _, _ => fun h => h
  | _, _, .alt ha hb, hl => fun h =>
    h.elim (fitFn_data ha fun h => hl (Or.inl h)) (fitFn_data hb fun h => hl (Or.inr h))
  | _, _, .fn hf, hl => by cases hf <;> exact (hl trivial).elim

/-- Whatever is fitted at data is data. -/
theorem fit_data {d : EVal α} {A : Value α} (hd : Means d A) (hdd : ¬ d.lostData) :
    ∀ {a : EVal α} {X : Value α}, Means a X → ¬ (fit d a).lostData
  | _, _, .data (d := x) _ => by
    have e : fit d (.data x true) = .data (x ⊓ d.dpart) true :=
      Evaluator.fitData_known (by simp [means_dknown hd])
    rw [e]; exact fun h => h
  | _, _, .alt ha hb => fun h => h.elim (fit_data hd hdd ha) (fit_data hd hdd hb)
  | a, _, .fn hf => by
    have e : fit d a = fitFn a d := by cases hf <;> rfl
    rw [e]
    exact fitFn_data hd hdd

theorem means_lookup : ∀ {Γ : List Bool} {ρ : EVal α} {ρ' : Env α}, MeansEnv Γ ρ ρ' →
    ∀ {i : Nat}, i < Γ.length → Means (lookup ρ i) (ρ' i)
  | _, _, _, .nil, i, hi => absurd hi (Nat.not_lt_zero i)
  | _, _, _, .cons hx _ _, 0, _ => hx
  | _, _, _, .cons _ _ henv, _ + 1, hi => means_lookup henv (Nat.lt_of_succ_lt_succ hi)

theorem lookup_data : ∀ {Γ : List Bool} {ρ : EVal α} {ρ' : Env α}, MeansEnv Γ ρ ρ' →
    ∀ {i : Nat}, Γ[i]? = some true → ¬ (lookup ρ i).lostData
  | _, _, _, .nil, _, hi => by simp at hi
  | _, _, _, .cons _ hd _, 0, hi => hd (by simpa using hi)
  | _, _, _, .cons _ _ henv, _ + 1, hi => lookup_data henv (by simpa using hi)

/-- A data term has data as its result. -/
theorem dataTm_data {Γ : List Bool} {e : ETerm α} (hd : DataTm Γ e) :
    ∀ {ρ r : EVal α} {ρ' : Env α}, Eval e ρ r → MeansEnv Γ ρ ρ' → ¬ r.lostData := by
  induction hd with
  | var hi =>
    intro ρ r ρ' h henv
    cases h with
    | var => exact lookup_data henv hi
  | const =>
    intro ρ r ρ' h _
    cases h with
    | const => exact fun h => h
  | prim =>
    intro ρ r ρ' h _
    cases h with
    | prim _ _ =>
      exact Evaluator.primV_cases _ _ _ (fun v => ¬ v.lostData) (fun _ _ h => h) (fun _ h => h)
  | sum _ _ iha ihb =>
    intro ρ r ρ' h henv
    cases h with
    | sum h₁ h₂ => exact fun h => h.elim (iha h₁ henv) (ihb h₂ henv)
  | ascribe _ ih =>
    intro ρ r ρ' h henv
    cases h with
    | ascribe h₁ _ => exact Evaluator.fit_lostData (ih h₁ henv)
  | fold =>
    intro ρ r ρ' h _
    cases h with
    | fold _ _ _ _ =>
      exact Evaluator.foldV_cases _ _ _ (fun v => ¬ v.lostData) (fun _ _ h => h) (fun _ h => h)
  | moved _ ih =>
    intro ρ r ρ' h henv
    cases h with
    | moved h₁ => exact fun hl => ih h₁ henv ((Evaluator.lostData_shiftV _ _).mp hl)

/-- Data moved `k` levels means what it meant, moved `k` levels. -/
theorem means_shift (k : Int) : ∀ {v : EVal α} {V : Value α}, Means v V → ¬ v.lostData →
    Means (Evaluator.shiftV k v) (moved k V)
  | _, _, .data hd, _ => Means.data (data_moved k hd)
  | _, _, .alt ha hb, hl =>
    Means.alt (means_shift k ha fun h => hl (Or.inl h)) (means_shift k hb fun h => hl (Or.inr h))
  | _, _, .fn hf, hl => by cases hf <;> exact (hl trivial).elim

/-! ## What is meant is known -/

mutual
  theorem means_known : ∀ {v : EVal α} {V : Value α}, Means v V → v.known = true
    | _, _, .data _ => rfl
    | _, _, .alt ha hb => by simp [Val.known, means_known ha, means_known hb]
    | _, _, .fn hf => fn_known hf
  theorem fn_known : ∀ {f : EVal α} {A : Value α} {h : Value α → Value α}, Fn f A h →
      f.known = true
    | _, _, _, .clo hd _ _ henv => by simp [Val.known, means_known hd, env_known henv]
    | _, _, _, .arrow ha _ hb => by simp [Val.known, means_known ha, means_known hb]
    | _, _, _, .cast hg ht => by simp [Val.known, fn_known hg, fn_known ht]
  theorem env_known : ∀ {Γ : List Bool} {ρ : EVal α} {ρ' : Env α}, MeansEnv Γ ρ ρ' →
      ρ.known = true
    | _, _, _, .nil => rfl
    | _, _, _, .cons hx _ henv => by simp [Val.known, means_known hx, env_known henv]
end

/-! ## Folding -/

mutual
  /-- Two functions that agree on all that is within `N` fold a tuple alike, when all the
  first is given is within `N`. -/
  theorem foldAtomW_congr {g g' : Value α → Value α} {N : Value α}
      (hg : ∀ x, x ⊑ N → g x = g' x) : ∀ a : Atom α, (∀ x, givenAtomW g a x → x ⊑ N) →
      foldAtomW g a = foldAtomW g' a
    | .leaf _ _, _ => rfl
    | .step _ _, _ => rfl
    | .box l w, h => by
      have ih := foldTupleW_congr hg w fun x hx => h x (Or.inr hx)
      show g (box l (foldTupleW g w)) = g' (box l (foldTupleW g' w))
      rw [← ih]
      exact hg _ (h _ (Or.inl rfl))
  theorem foldTupleW_congr {g g' : Value α → Value α} {N : Value α}
      (hg : ∀ x, x ⊑ N → g x = g' x) : ∀ w : Tuple α, (∀ x, givenTupleW g w x → x ⊑ N) →
      foldTupleW g w = foldTupleW g' w
    | [], _ => rfl
    | a :: w, h => by
      show foldAtomW g a ⋅ foldTupleW g w = foldAtomW g' a ⋅ foldTupleW g' w
      rw [foldAtomW_congr hg a fun x hx => h x (Or.inl hx),
        foldTupleW_congr hg w fun x hx => h x (Or.inr hx)]
end

mutual
  /-- Data folded with a function that gives data for all it is given is data. -/
  theorem foldAtomW_data {g : Value α → Value α} : ∀ a : Atom α, a.isData →
      (∀ x, givenAtomW g a x → g x ⊑ anything) → foldAtomW g a ⊑ anything
    | .leaf x n, _, _ => fun w hw => by
      have e : w = [Atom.leaf x n] := hw
      rw [e]; exact ⟨trivial, trivial⟩
    | .step _ _, hd, _ => hd.elim
    | .box _ _, _, h => h _ (Or.inl rfl)
  theorem foldTupleW_data {g : Value α → Value α} : ∀ w : Tuple α, isData w →
      (∀ x, givenTupleW g w x → g x ⊑ anything) → foldTupleW g w ⊑ anything
    | [], _, _ => fun w hw => by
      have e : w = [] := hw
      rw [e]; exact trivial
    | a :: w, hd, h =>
      data_tuple (foldAtomW_data a hd.1 fun x hx => h x (Or.inl hx))
        (foldTupleW_data w hd.2 fun x hx => h x (Or.inr hx))
end

/-- What a function takes holds no function. -/
theorem means_dom_data : ∀ {f : EVal α} {F : Value α}, Means f F → f.dom.dpart ⊑ anything
  | _, _, .data _ => nothing_data
  | _, _, .alt hu hv => data_sum (means_dom_data hu) (means_dom_data hv)
  | _, _, .fn hf => by
    obtain ⟨hdom, hdd⟩ := fn_dom hf
    rw [← (means_data hdom hdd).1]
    exact (means_data hdom hdd).2

theorem means_sure : ∀ {v : EVal α} {V : Value α}, Means v V → v.sure = v
  | _, _, .data _ => rfl
  | _, _, .alt _ _ => rfl
  | _, _, .fn hf => by cases hf <;> rfl

/-- Nothing, applied, gives nothing. -/
theorem apply_absent : ∀ {f : EVal α} {F : Value α}, Means f F → f.absent →
    ∀ {a r : EVal α}, Apply f a r → r.dpart = nothing
  | _, _, .data _, _, _, _, h => by
    cases h with
    | fn hfun _ => simp [Val.isFun] at hfun
    | data => rfl
  | _, _, .alt hu hv, habs, _, _, h => by
    cases h with
    | fn hfun _ => simp [Val.isFun] at hfun
    | alt h₁ h₂ =>
      show _ ⊔ _ = nothing
      rw [apply_absent hu habs.1 h₁, apply_absent hv habs.2 h₂, sum_nothing]
  | _, _, .fn hf, habs, _, _, _ => by cases hf <;> exact habs.elim

/-- The fold of a run, with the sets as data, is the `fold` of what is meant [31.7]. -/
theorem means_fold {fv av : EVal α} {F X : Value α} {r s : Value α → EVal α}
    (hf : Means fv F) (ha : Means av X) (had : ¬ av.lostData)
    (hk : ∀ x, (r x).dknown = true)
    (hr : ∀ x, x ⊑ fv.dom.dpart → Means (r x) (app F x) ∧ ¬ (r x).lostData)
    (habs : fv.absent → ∀ x, (r x).dpart = nothing)
    (hneeds : ¬ fv.absent →
      needsWith (up fun x => (r x).dpart) av.dpart ⊑ fv.dom.dpart) :
    Means (foldV av r s) (fold F X) := by
  obtain ⟨eX, dX⟩ := means_data ha had
  have hform : foldV av r s = .data (foldWith (up fun x => (r x).dpart) X) true := by
    rw [Evaluator.foldV_known (by
      simp [means_dknown ha, (Evaluator.allKnown_iff r).mpr hk]), ← eX]
    rfl
  rw [hform, ← foldWith_app]
  have key : ∃ N : Value α, (∀ x, x ⊑ N → up (fun x => (r x).dpart) x = app F x) ∧
      (∀ x, x ⊑ N → app F x ⊑ anything) ∧
      (∀ x, givenWith (up fun x => (r x).dpart) X x → x ⊑ N) := by
    rcases Classical.em fv.absent with hab | hab
    · refine ⟨fun _ => True, ?_, ?_, ?_⟩
      · intro x _
        rw [means_absent hf hab, nothing_app]
        apply within_antisymm _ (nothing_within _)
        rintro w ⟨y, _, hw⟩
        rw [habs hab y] at hw; exact hw
      · intro x _
        rw [means_absent hf hab, nothing_app]; exact nothing_data
      · exact fun _ _ _ _ => trivial
    · refine ⟨fv.dom.dpart, ?_, ?_, ?_⟩
      · intro x hx
        have agree : ∀ y, y ⊑ fv.dom.dpart → (r y).dpart = app F y := fun y hy =>
          ((means_data (hr y hy).1 (hr y hy).2).1).symm
        apply within_antisymm
        · rintro w ⟨y, hy, hw⟩
          rw [agree y (within_trans hy hx)] at hw
          exact app_mono (within_refl F) hy w hw
        · rw [← agree x hx]; exact within_up (fun x => (r x).dpart) x
      · exact fun x hx => (means_data (hr x hx).1 (hr x hx).2).2
      · intro x hx
        rw [eX] at hx
        exact within_trans (fun w hw => ⟨x, hx, hw⟩) (hneeds hab)
  obtain ⟨N, hagree, hdata, hgiven⟩ := key
  have same : ∀ w, X w → foldTupleW (up fun x => (r x).dpart) w = foldTupleW (app F) w :=
    fun w hw => foldTupleW_congr hagree w fun x hx => hgiven x ⟨w, hw, hx⟩
  have e : foldWith (up fun x => (r x).dpart) X = foldWith (app F) X := by
    ext v; constructor
    · rintro ⟨w, hw, hv⟩; exact ⟨w, hw, by rw [← same w hw]; exact hv⟩
    · rintro ⟨w, hw, hv⟩; exact ⟨w, hw, by rw [same w hw]; exact hv⟩
  rw [← e]
  refine Means.data ?_
  rintro v ⟨w, hw, hv⟩
  refine foldTupleW_data w (dX w hw) (fun x hx => ?_) v hv
  have hxN := hgiven x ⟨w, hw, hx⟩
  rw [hagree x hxN]
  exact hdata x hxN

/-! ## The theorem -/

theorem part_clean {e e' : ETerm α} {ρ : EVal α} (hd : ¬ Drops e ρ) (h : e' ∈ e.parts) :
    ¬ Drops e' ρ :=
  fun h' => hd (Drops.part h h')

/-- The result of an operation on data, known. -/
theorem means_prim (o : Evaluator.Op (Value α)) {x y : EVal α} {X Y : Value α}
    (hx : Means x X) (hy : Means y Y) (hxd : ¬ x.lostData) (hyd : ¬ y.lostData)
    (ho : o.run X Y ⊑ anything) : Means (primV o x y) (o.run X Y) := by
  rw [Evaluator.primV_known (by simp [means_dknown hx, means_dknown hy]),
    ← (means_data hx hxd).1, ← (means_data hy hyd).1]
  exact Means.data ho

mutual
  /-- A run that drops nothing gives what the term means [31.6]. -/
  theorem Eval.means {Γ : List Bool} {e : ETerm α} {e' : Term α} {ρ r : EVal α} {ρ' : Env α}
      (h : Eval e ρ r) (htr : Tr Γ e e') (henv : MeansEnv Γ ρ ρ') (hd : ¬ Drops e ρ) :
      Means r (e'.eval ρ') :=
    match e, e', ρ, r, h, htr with
    | _, _, _, _, .var i ρ, .var hi => means_lookup henv hi
    | _, _, _, _, .const d ρ, .const hdata => Means.data hdata
    | _, _, _, _, .prim h₁ h₂, .tuple t₁ t₂ => by
      have hx := Eval.means h₁ t₁ henv (part_clean hd (by simp [Evaluator.Term.parts]))
      have hy := Eval.means h₂ t₂ henv (part_clean hd (by simp [Evaluator.Term.parts]))
      have hxd : ¬ _ := fun hl => hd (Drops.prim_left h₁ hl)
      have hyd : ¬ _ := fun hl => hd (Drops.prim_right h₂ hl)
      exact means_prim tupleOp hx hy hxd hyd
        (data_tuple (means_data hx hxd).2 (means_data hy hyd).2)
    | _, _, _, _, .prim h₁ h₂, .meet t₁ t₂ => by
      have hx := Eval.means h₁ t₁ henv (part_clean hd (by simp [Evaluator.Term.parts]))
      have hy := Eval.means h₂ t₂ henv (part_clean hd (by simp [Evaluator.Term.parts]))
      have hxd : ¬ _ := fun hl => hd (Drops.prim_left h₁ hl)
      have hyd : ¬ _ := fun hl => hd (Drops.prim_right h₂ hl)
      exact means_prim meetOp hx hy hxd hyd (data_meet (means_data hx hxd).2 _)
    | _, _, _, _, .prim h₁ h₂, .join t₁ t₂ => by
      have hx := Eval.means h₁ t₁ henv (part_clean hd (by simp [Evaluator.Term.parts]))
      have hy := Eval.means h₂ t₂ henv (part_clean hd (by simp [Evaluator.Term.parts]))
      have hxd : ¬ _ := fun hl => hd (Drops.prim_left h₁ hl)
      have hyd : ¬ _ := fun hl => hd (Drops.prim_right h₂ hl)
      exact means_prim sumOp hx hy hxd hyd
        (data_sum (means_data hx hxd).2 (means_data hy hyd).2)
    | _, _, _, _, .prim h₁ h₂, .boxed (l := l) t₁ => by
      have hx := Eval.means h₁ t₁ henv (part_clean hd (by simp [Evaluator.Term.parts]))
      have hy := Eval.means h₂ t₁ henv (part_clean hd (by simp [Evaluator.Term.parts]))
      have hxd : ¬ _ := fun hl => hd (Drops.prim_left h₁ hl)
      have hyd : ¬ _ := fun hl => hd (Drops.prim_right h₂ hl)
      have := means_prim (boxOp l) hx hy hxd hyd (data_box l (means_data hx hxd).2)
      rw [Term.eval, Linear.run_boxing]
      exact this
    | _, _, _, _, .sum h₁ h₂, .sum t₁ t₂ =>
      Means.alt (Eval.means h₁ t₁ henv (part_clean hd (by simp [Evaluator.Term.parts])))
        (Eval.means h₂ t₂ henv (part_clean hd (by simp [Evaluator.Term.parts])))
    | _, _, _, _, .ascribe h₁ h₂, .ascribe t₁ t₂ =>
      means_fit (Eval.means h₂ t₂ henv (part_clean hd (by simp [Evaluator.Term.parts])))
        (Eval.means h₁ t₁ henv (part_clean hd (by simp [Evaluator.Term.parts])))
    | _, _, _, _, .define h₁ h₂, .define (v' := v') (e' := e') hdata t₁ t₂ => by
      have hx := Eval.means h₁ t₁ henv (part_clean hd (by simp [Evaluator.Term.parts]))
      show Means _ (e'.eval (Env.cons (v'.eval ρ') ρ'))
      exact Eval.means h₂ t₂
        (MeansEnv.cons hx (fun hb => dataTm_data (hdata hb) h₁ henv) henv)
        (fun h => hd (Drops.define h₁ h))
    | _, _, _, _, .lam h₁, .lam hdata t₁ t₂ =>
      Means.fn (Fn.clo (Eval.means h₁ t₁ henv (part_clean hd (by simp [Evaluator.Term.parts])))
        (dataTm_data hdata h₁ henv) t₂ henv)
    | _, _, _, _, .arrow h₁ h₂, .arrow (a' := a') (b' := b') hdata t₁ t₂ => by
      rw [Term.eval_arrow]
      exact Means.fn (Fn.arrow
        (Eval.means h₁ t₁ henv (part_clean hd (by simp [Evaluator.Term.parts])))
        (dataTm_data hdata h₁ henv)
        (Eval.means h₂ t₂ henv (part_clean hd (by simp [Evaluator.Term.parts]))))
    | _, _, _, _, .fold (fv := fv) (av := av) (r := r) h₁ h₂ h₃ _, .fold t₁ t₂ => by
      have hf := Eval.means h₁ t₁ henv (part_clean hd (by simp [Evaluator.Term.parts]))
      have ha := Eval.means h₂ t₂ henv (part_clean hd (by simp [Evaluator.Term.parts]))
      have hfk : fv.known = true := means_known hf
      refine means_fold hf ha (fun hl => hd (Drops.fold_value h₂ hl))
        (fun x => Evaluator.known_dknown (Evaluator.Apply.known (h₃ x) hfk rfl))
        (fun x hx => ?_) (fun hab x => apply_absent hf hab (h₃ x)) (fun hab => ?_)
      · exact ⟨Apply.means (h₃ x) hf (Means.data (within_trans hx (means_dom_data hf)))
          (fun h => hd (Drops.fold_handler h₁ hx h)),
          fun hl => hd (Drops.fold_result h₁ hx (h₃ x) hl)⟩
      · have hsure : fv.sure = fv := means_sure hf
        refine Classical.byContradiction fun hn => hd (Drops.fold_needs h₁ h₂ h₃ hab ?_)
        rw [hsure]
        exact Or.inl hn
    | _, _, _, _, .moved (k := k) h₁, .moved hdata t₁ => by
      rw [Term.eval_movedBy]
      exact means_shift k
        (Eval.means h₁ t₁ henv (part_clean hd (by simp [Evaluator.Term.parts])))
        (dataTm_data hdata h₁ henv)
    | _, _, _, _, .app h₁ h₂ h₃, .app t₁ t₂ =>
      Apply.means h₃ (Eval.means h₁ t₁ henv (part_clean hd (by simp [Evaluator.Term.parts])))
        (Eval.means h₂ t₂ henv (part_clean hd (by simp [Evaluator.Term.parts])))
        (fun h => hd (Drops.app_run h₁ h₂ h))
  termination_by structural h
  /-- Applying what means `F` to what means `X` gives what means `F X` [31.6]. -/
  theorem Apply.means {f a r : EVal α} {F X : Value α} (h : Apply f a r) (hf : Means f F)
      (ha : Means a X) (hd : ¬ DropsApply f a) : Means r (app F X) :=
    match f, a, r, h, hf with
    | _, _, _, .fn hfun hrun, .fn hfn => by
      obtain ⟨hdom, hdd⟩ := fn_dom hfn
      have hr := Run.means hrun hfn (means_fit hdom ha) (fit_data hdom hdd ha)
        (meet_within_right _ _) (fun h => hd (DropsApply.fn hfun h))
      rw [app_lambda (fn_cont hfn)]
      exact hr
    | _, _, _, .fn hfun _, .data _ => by simp [Val.isFun] at hfun
    | _, _, _, .fn hfun _, .alt _ _ => by simp [Val.isFun] at hfun
    | _, _, _, .alt h₁ h₂, .alt hu hv => by
      rw [app_sum]
      exact Means.alt (Apply.means h₁ hu ha (fun h => hd (DropsApply.alt_left h)))
        (Apply.means h₂ hv ha (fun h => hd (DropsApply.alt_right h)))
    | _, _, _, .alt _ _, .fn hfn => by cases hfn
    | _, _, _, .maybe _, .fn hfn => by cases hfn
    | _, _, _, .data, .data hdata => by
      rw [data_app hdata]
      exact means_nothing
    | _, _, _, .data, .fn hfn => by cases hfn
    | _, _, _, .pair, .fn hfn => by cases hfn
    | _, _, _, .box, .fn hfn => by cases hfn
  termination_by structural h
  /-- A function that means the lambda of `A` and `h`, run on data `P` within `A`, gives what
  means `h P`, and nothing when `P` is [31.6]. -/
  theorem Run.means {f p r : EVal α} {A P : Value α} {k : Value α → Value α} (h : Run f p r)
      (hf : Fn f A k) (hp : Means p P) (hpd : ¬ p.lostData) (hPA : P ⊑ A)
      (hd : ¬ DropsRun f p) : Means r (guarded P (k P)) :=
    match f, p, r, h, hf with
    | _, _, _, .clo_none hn, .clo _ _ _ _ => by
      rw [means_absent hp hn, guarded_nothing]
      exact means_nothing
    | _, _, _, .clo hpres hbody, .clo _ _ htr henv => by
      have hna : ¬ _ := fun hn => Evaluator.not_present_of_absent hn hpres
      rw [guarded_of_inhabited (means_present hp hpd hpres)]
      exact Eval.means hbody htr (MeansEnv.cons hp (fun _ => hpd) henv)
        (fun h => hd (DropsRun.clo hna (by rw [Evaluator.sure_of_present hpres]; exact h)))
    | _, _, _, .clo_maybe hn hnp _, .clo _ _ _ _ =>
      ((means_settled hp hpd).elim (fun h => hn h) (fun h => hnp h)).elim
    | _, _, _, .arrow_none hn, .arrow _ _ _ => by
      rw [means_absent hp hn, guarded_nothing]
      exact means_nothing
    | _, _, _, .arrow hpres, .arrow _ _ hb => by
      rw [guarded_of_inhabited (means_present hp hpd hpres)]
      exact hb
    | _, _, _, .arrow_maybe hn hnp, .arrow _ _ _ =>
      ((means_settled hp hpd).elim (fun h => hn h) (fun h => hnp h)).elim
    | _, _, _, .cast (r := r') (s := s) h₁ h₂, .cast (A := Ag) (P := At) (h := kg) (k := kt)
        hg ht => by
      have hPg : P ⊑ Ag := within_trans hPA (meet_within_right _ _)
      have hPt : P ⊑ At := within_trans hPA (meet_within_left _ _)
      have hr := Apply.means h₁ (Means.fn hg) hp (fun h => hd (DropsRun.cast_fun h))
      rw [app_lambda (fn_cont hg), (within_iff_meet _ _).mp hPg] at hr
      obtain ⟨S, hs, hS⟩ := Res.means h₂ ht hp hpd hPt
        (fun hna h => hd (DropsRun.cast_type hna h))
      have := means_fit hs hr
      rw [guarded_meet] at this
      have e : guarded P (kg P ⊓ kt P) = guarded P (kg P ⊓ S) := by
        rw [← guarded_meet_guarded, ← hS, guarded_meet_guarded]
      rw [e]
      exact this
    | _, _, _, .other hnf, hf => by
      rw [fn_isFun hf] at hnf
      exact Bool.noConfusion hnf
  termination_by structural h
  /-- The type of the result that a function type gives means what its body gives [31.6]. -/
  theorem Res.means {t p s : EVal α} {A P : Value α} {k : Value α → Value α} (h : Res t p s)
      (ht : Fn t A k) (hp : Means p P) (hpd : ¬ p.lostData) (hPA : P ⊑ A)
      (hd : t.isArrow = false → ¬ DropsRun t p) :
      ∃ S, Means s S ∧ guarded P S = guarded P (k P) :=
    match t, p, s, h, ht with
    | _, _, _, .arrow, .arrow _ _ hb => ⟨_, hb, rfl⟩
    | _, _, _, .other hna hrun, ht =>
      ⟨_, Run.means hrun ht hp hpd hPA (hd hna), guarded_guarded _ _⟩
  termination_by structural h
end

/-- A program run on nothing but itself: when it drops nothing, its result is what it means
[31.8]. -/
theorem run_gives_meaning {e : ETerm α} {e' : Term α} {r : EVal α} (h : Eval e .nothing r)
    (htr : Tr [] e e') (hd : ¬ Drops e .nothing) (ρ' : Env α) : Means r (e'.eval ρ') :=
  Eval.means h htr MeansEnv.nil hd

/-- And when the result is data, it is the set of tuples the program means [31.8]. -/
theorem data_run_gives_meaning {e : ETerm α} {e' : Term α} {r : EVal α}
    (h : Eval e .nothing r) (htr : Tr [] e e') (hd : ¬ Drops e .nothing) (hr : ¬ r.lostData)
    (ρ' : Env α) : r.dpart = e'.eval ρ' :=
  ((means_data (run_gives_meaning h htr hd ρ') hr).1).symm

end Nagelfluh
