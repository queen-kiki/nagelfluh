/-!
# Evaluation terminates

The other files say what a term means. This one says how a term is run, and proves that every
run ends, with one result. Checking a program is running another program, `up e`, on types, so
every check ends too.

## The evaluator

A value is a tree: data, a pair, a box, or a function. A function is a closure, `clo`, the
value of a lambda: its domain, its body, and the values around it; or a function restricted to
a type, `cast`.

Every value can be used as a type. Data is a type of data; a pair or a box is the type of pairs
or boxes of its parts; and any function is a function type: it takes what its domain takes, and
the type of the result is what it gives for the argument. `A -> B` is the function type that
gives `B` whatever the argument is. So a function type may depend on its argument.

`Eval e ρ r` reads "`e`, in the environment `ρ`, has the result `r`"; it is given by rules, one
per former. `Apply f a r` is `f a = r`. `Run f p r` is `f` on a parameter `p` that already fits
its domain. `Fold f v r` is `fold f v = r`.

Data sits at levels, and `moved k e` is `e` moved `k` levels: `lift e` is `moved 1 e`. A
function is moved with its domain, every constant and operation in its body, and the values it
was made among. Moving everything by the same number of levels changes nothing about a run
(`Eval.shift`): a program one level up, on values one level up, gives the result one level up.
That is checking, said for the evaluator.

What makes every run end is how a value meets a type (`fit`):

- data meets a data type as itself;
- a function meets a data type as nothing: a data type holds no function;
- a function `g` meets a function type `t` as `g` restricted to it, `cast g t`. Restricted, `g`
  takes only what fits the domain of `t`, and its result is fitted to the type `t` gives for
  that argument. A function is never passed on whole.

## The proof

`Good v P`: `v` is a good value, and used as a type its members are the values in `P`. It is
given by rules. A function is good when its domain is good, it has a result on every member of
its domain, and those results are good. Its members are the functions restricted to it that
have a result on every member of the domain, the result fitted to the result type being a
member of that type.

1. `refit`: a member of one good type, fitted at another, is a member of that one.
2. `members_good`: a member of a good type is a good value.
3. `good_fits`: a good value fitted at a good type is a member of it.
4. `good_shift`: a good value moved to another level is good.
5. `eval_total`: in a good environment every term has a result, and its results are good.
6. `all_good`: every value is good.
7. `terminates`: so every term has a result in every environment.
8. `one_result`: and only one, so the rules are an evaluator.

## What this evaluator leaves out

It is a model of how a program is run, and it is not proved to compute the meaning `Term.eval`
of `Term.lean`.

- A value is one tree, not a sum of alternatives; a pair stands for tuples and sums alike.
- All data fits every data type, whatever its level: what a data type drops is not modelled.
  So every data type here behaves as `Any` does.
- A pair of functions gives each the whole argument: cutting the argument is not modelled.
-/

namespace Nagelfluh.Run

/-! ## Terms and values -/

/-- A term. Variables are counted from the nearest binder. -/
inductive Term (δ : Type) where
  | var (i : Nat)
  | leaf (d : δ)
  | pair (a b : Term δ)
  | fst (e : Term δ)
  | snd (e : Term δ)
  | box (e : Term δ)
  | unbox (e : Term δ)
  /-- An operation on data, such as `+`. -/
  | prim (o : δ → δ → δ) (a b : Term δ)
  /-- `e :: T` -/
  | ascribe (e T : Term δ)
  /-- `x = v; e` -/
  | define (v e : Term δ)
  /-- `(x :: D) => e` -/
  | lam (D e : Term δ)
  /-- `A -> B` -/
  | arrow (a b : Term δ)
  | app (f a : Term δ)
  | fold (f a : Term δ)
  /-- `e` moved `k` levels: `lift e` is `moved 1 e`, one level down is `moved (-1) e`. -/
  | moved (k : Int) (e : Term δ)

/-- A value. An environment is a value too: pairs nested to the right. -/
inductive Val (δ : Type) where
  | nothing
  | leaf (d : δ)
  | pair (a b : Val δ)
  | box (a : Val δ)
  /-- The value of a lambda: its domain, its body, the environment it was made in. -/
  | clo (dom : Val δ) (body : Term δ) (env : Val δ)
  /-- The function `f` restricted to the type `t`. -/
  | cast (f t : Val δ)

variable {δ : Type}

/-- The value is a function. -/
def Val.isFun : Val δ → Bool
  | .clo _ _ _ => true
  | .cast _ _ => true
  | _ => false

/-- What a function takes. A restricted function takes what the type it is restricted to
takes. -/
def Val.dom : Val δ → Val δ
  | .clo d _ _ => d
  | .cast _ t => t.dom
  | _ => .nothing

def Val.fst : Val δ → Val δ
  | .pair a _ => a
  | _ => .nothing

def Val.snd : Val δ → Val δ
  | .pair _ b => b
  | _ => .nothing

def Val.unbox : Val δ → Val δ
  | .box a => a
  | _ => .nothing

/-- Variable `i` of an environment. -/
def lookup : Val δ → Nat → Val δ
  | .pair x _, 0 => x
  | .pair _ ρ, i + 1 => lookup ρ i
  | _, _ => .nothing

def primV (o : δ → δ → δ) : Val δ → Val δ → Val δ
  | .leaf a, .leaf b => .leaf (o a b)
  | _, _ => .nothing

/-- `fit τ v`: the part of the value `v` that fits the type `τ`. -/
def fit : Val δ → Val δ → Val δ
  | .leaf _, .leaf d => .leaf d
  | .pair σ ρ, .pair a b => .pair (fit σ a) (fit ρ b)
  | .box σ, .box a => .box (fit σ a)
  | .clo d e ρ, .clo d' e' ρ' => .cast (.clo d' e' ρ') (.clo d e ρ)
  | .clo d e ρ, .cast g u => .cast (.cast g u) (.clo d e ρ)
  | .cast f t, .clo d' e' ρ' => .cast (.clo d' e' ρ') (.cast f t)
  | .cast f t, .cast g u => .cast (.cast g u) (.cast f t)
  | _, _ => .nothing

/-- What kind of value: nothing, data, a pair, a box, a function. -/
def shape : Val δ → Nat
  | .nothing => 0
  | .leaf _ => 1
  | .pair _ _ => 2
  | .box _ => 3
  | .clo _ _ _ => 4
  | .cast _ _ => 4

/-! ## Fitting -/

theorem fit_nothing (τ : Val δ) : fit τ (.nothing : Val δ) = .nothing := by
  cases τ <;> rfl

theorem fit_at_nothing (v : Val δ) : fit (.nothing : Val δ) v = .nothing := by
  cases v <;> rfl

/-- A function meets a function type as that function restricted to it. -/
theorem fit_fun_fun {t v : Val δ} (ht : t.isFun = true) (hv : v.isFun = true) :
    fit t v = .cast v t := by
  cases t <;> cases v <;> first | rfl | simp [Val.isFun] at ht hv

/-- Values of different kinds do not fit: a function is not data, data is not a function. -/
theorem fit_shape_ne {τ v : Val δ} (h : shape τ ≠ shape v) : fit τ v = .nothing := by
  cases τ <;> cases v <;> first | rfl | simp [shape] at h

theorem shape_fun {f : Val δ} (hf : f.isFun = true) : shape f = 4 := by
  cases f <;> first | rfl | simp [Val.isFun] at hf

/-! ## Levels -/

/-- Data sits at levels: `sh k d` is `d` moved `k` levels. Moving by nothing changes nothing,
and moving twice is moving by the sum. -/
class Levels (δ : Type) where
  sh : Int → δ → δ
  sh_zero : ∀ d, sh 0 d = d
  sh_add : ∀ j k d, sh k (sh j d) = sh (j + k) d

variable [Levels δ]

theorem Levels.sh_cancel (k : Int) (d : δ) : Levels.sh (-k) (Levels.sh k d) = d := by
  rw [Levels.sh_add, Int.add_right_neg, Levels.sh_zero]

/-- An operation on data, moved `k` levels: move the arguments back, operate, move the result. -/
def movedOp (k : Int) (o : δ → δ → δ) : δ → δ → δ :=
  fun x y => Levels.sh k (o (Levels.sh (-k) x) (Levels.sh (-k) y))

/-- A term moved `k` levels: every constant and every operation in it moved. -/
def Term.shift (k : Int) : Term δ → Term δ
  | .var i => .var i
  | .leaf d => .leaf (Levels.sh k d)
  | .pair a b => .pair (a.shift k) (b.shift k)
  | .fst e => .fst (e.shift k)
  | .snd e => .snd (e.shift k)
  | .box e => .box (e.shift k)
  | .unbox e => .unbox (e.shift k)
  | .prim o a b => .prim (movedOp k o) (a.shift k) (b.shift k)
  | .ascribe e T => .ascribe (e.shift k) (T.shift k)
  | .define v e => .define (v.shift k) (e.shift k)
  | .lam D e => .lam (D.shift k) (e.shift k)
  | .arrow a b => .arrow (a.shift k) (b.shift k)
  | .app f a => .app (f.shift k) (a.shift k)
  | .fold f a => .fold (f.shift k) (a.shift k)
  | .moved i e => .moved i (e.shift k)

/-- A value moved `k` levels. A function is moved with its domain, its body, and the values it
was made among. -/
def shiftV (k : Int) : Val δ → Val δ
  | .nothing => .nothing
  | .leaf d => .leaf (Levels.sh k d)
  | .pair a b => .pair (shiftV k a) (shiftV k b)
  | .box a => .box (shiftV k a)
  | .clo d e ρ => .clo (shiftV k d) (e.shift k) (shiftV k ρ)
  | .cast g t => .cast (shiftV k g) (shiftV k t)

theorem movedOp_movedOp (j k : Int) (o : δ → δ → δ) :
    movedOp k (movedOp j o) = movedOp (j + k) o := by
  funext x y
  have h : (-k : Int) + -j = -(j + k) := by omega
  simp only [movedOp, Levels.sh_add, h]

theorem movedOp_zero (o : δ → δ → δ) : movedOp 0 o = o := by
  funext x y
  simp [movedOp, Levels.sh_zero]

theorem Term.shift_shift (j k : Int) (e : Term δ) : (e.shift j).shift k = e.shift (j + k) := by
  induction e with
  | var i => rfl
  | leaf d => simp [Term.shift, Levels.sh_add]
  | prim o a b iha ihb => simp [Term.shift, movedOp_movedOp, iha, ihb]
  | moved i e ih => simp [Term.shift, ih]
  | pair a b iha ihb => simp [Term.shift, iha, ihb]
  | fst e ih => simp [Term.shift, ih]
  | snd e ih => simp [Term.shift, ih]
  | box e ih => simp [Term.shift, ih]
  | unbox e ih => simp [Term.shift, ih]
  | ascribe a b iha ihb => simp [Term.shift, iha, ihb]
  | define a b iha ihb => simp [Term.shift, iha, ihb]
  | lam a b iha ihb => simp [Term.shift, iha, ihb]
  | arrow a b iha ihb => simp [Term.shift, iha, ihb]
  | app a b iha ihb => simp [Term.shift, iha, ihb]
  | fold a b iha ihb => simp [Term.shift, iha, ihb]

theorem Term.shift_zero (e : Term δ) : e.shift 0 = e := by
  induction e with
  | var i => rfl
  | leaf d => simp [Term.shift, Levels.sh_zero]
  | prim o a b iha ihb => simp [Term.shift, movedOp_zero, iha, ihb]
  | moved i e ih => simp [Term.shift, ih]
  | pair a b iha ihb => simp [Term.shift, iha, ihb]
  | fst e ih => simp [Term.shift, ih]
  | snd e ih => simp [Term.shift, ih]
  | box e ih => simp [Term.shift, ih]
  | unbox e ih => simp [Term.shift, ih]
  | ascribe a b iha ihb => simp [Term.shift, iha, ihb]
  | define a b iha ihb => simp [Term.shift, iha, ihb]
  | lam a b iha ihb => simp [Term.shift, iha, ihb]
  | arrow a b iha ihb => simp [Term.shift, iha, ihb]
  | app a b iha ihb => simp [Term.shift, iha, ihb]
  | fold a b iha ihb => simp [Term.shift, iha, ihb]

/-- Moving by `j` and then by `k` is moving by `j + k`. -/
theorem shiftV_shiftV (j k : Int) (v : Val δ) : shiftV k (shiftV j v) = shiftV (j + k) v := by
  induction v with
  | nothing => rfl
  | leaf d => simp [shiftV, Levels.sh_add]
  | pair a b iha ihb => simp [shiftV, iha, ihb]
  | box a ih => simp [shiftV, ih]
  | clo d e ρ ihd ihρ => simp [shiftV, ihd, ihρ, Term.shift_shift]
  | cast g t ihg iht => simp [shiftV, ihg, iht]

/-- Moving by nothing changes nothing. -/
theorem shiftV_zero (v : Val δ) : shiftV 0 v = v := by
  induction v with
  | nothing => rfl
  | leaf d => simp [shiftV, Levels.sh_zero]
  | pair a b iha ihb => simp [shiftV, iha, ihb]
  | box a ih => simp [shiftV, ih]
  | clo d e ρ ihd ihρ => simp [shiftV, ihd, ihρ, Term.shift_zero]
  | cast g t ihg iht => simp [shiftV, ihg, iht]

/-- Moving there and back changes nothing. -/
@[simp] theorem shiftV_cancel (k : Int) (v : Val δ) : shiftV (-k) (shiftV k v) = v := by
  rw [shiftV_shiftV, Int.add_right_neg, shiftV_zero]

@[simp] theorem shiftV_cancel' (k : Int) (v : Val δ) : shiftV k (shiftV (-k) v) = v := by
  rw [shiftV_shiftV, Int.add_left_neg, shiftV_zero]

theorem shiftV_eq_iff {k : Int} {a b : Val δ} : shiftV k a = b ↔ a = shiftV (-k) b :=
  ⟨fun h => by rw [← h, shiftV_cancel], fun h => by rw [h, shiftV_cancel']⟩

theorem shiftV_eq_nothing {k : Int} {v : Val δ} : shiftV k v = .nothing ↔ v = .nothing := by
  rw [shiftV_eq_iff]; exact Iff.rfl

@[simp] theorem isFun_shiftV (k : Int) (v : Val δ) : (shiftV k v).isFun = v.isFun := by
  cases v <;> rfl

theorem dom_shiftV (k : Int) (v : Val δ) : (shiftV k v).dom = shiftV k v.dom := by
  induction v with
  | cast g t _ iht => exact iht
  | _ => rfl

theorem fst_shiftV (k : Int) (v : Val δ) : (shiftV k v).fst = shiftV k v.fst := by
  cases v <;> rfl

theorem snd_shiftV (k : Int) (v : Val δ) : (shiftV k v).snd = shiftV k v.snd := by
  cases v <;> rfl

theorem unbox_shiftV (k : Int) (v : Val δ) : (shiftV k v).unbox = shiftV k v.unbox := by
  cases v <;> rfl

theorem lookup_shiftV (k : Int) : ∀ (ρ : Val δ) (i : Nat),
    lookup (shiftV k ρ) i = shiftV k (lookup ρ i)
  | .pair _ _, 0 => rfl
  | .pair _ ρ, i + 1 => lookup_shiftV k ρ i
  | .nothing, _ => rfl
  | .leaf _, _ => rfl
  | .box _, _ => rfl
  | .clo _ _ _, _ => rfl
  | .cast _ _, _ => rfl

theorem primV_shiftV (k : Int) (o : δ → δ → δ) (x y : Val δ) :
    primV (movedOp k o) (shiftV k x) (shiftV k y) = shiftV k (primV o x y) := by
  cases x <;> cases y <;> first | rfl | simp [primV, shiftV, movedOp, Levels.sh_cancel]

/-- Fitting commutes with moving levels. -/
theorem fit_shiftV (k : Int) (t : Val δ) :
    ∀ v : Val δ, fit (shiftV k t) (shiftV k v) = shiftV k (fit t v) := by
  induction t with
  | pair σ ρ ih₁ ih₂ =>
    intro v
    cases v with
    | pair a b =>
      show Val.pair (fit (shiftV k σ) (shiftV k a)) (fit (shiftV k ρ) (shiftV k b)) = _
      rw [ih₁ a, ih₂ b]; rfl
    | _ => rfl
  | box σ ih =>
    intro v
    cases v with
    | box a => show Val.box (fit (shiftV k σ) (shiftV k a)) = _; rw [ih a]; rfl
    | _ => rfl
  | nothing => intro v; cases v <;> rfl
  | leaf d => intro v; cases v <;> rfl
  | clo d e ρ _ _ => intro v; cases v <;> rfl
  | cast g t _ _ => intro v; cases v <;> rfl

/-! ## The rules -/

mutual
  /-- `Eval e ρ r`: the term `e`, in the environment `ρ`, has the result `r`. -/
  inductive Eval : Term δ → Val δ → Val δ → Prop
    | var (i : Nat) (ρ : Val δ) : Eval (.var i) ρ (lookup ρ i)
    | leaf (d : δ) (ρ : Val δ) : Eval (.leaf d) ρ (.leaf d)
    | pair {a b : Term δ} {ρ x y : Val δ} :
        Eval a ρ x → Eval b ρ y → Eval (.pair a b) ρ (.pair x y)
    | fst {e : Term δ} {ρ v : Val δ} : Eval e ρ v → Eval (.fst e) ρ v.fst
    | snd {e : Term δ} {ρ v : Val δ} : Eval e ρ v → Eval (.snd e) ρ v.snd
    | box {e : Term δ} {ρ v : Val δ} : Eval e ρ v → Eval (.box e) ρ (.box v)
    | unbox {e : Term δ} {ρ v : Val δ} : Eval e ρ v → Eval (.unbox e) ρ v.unbox
    | prim {o : δ → δ → δ} {a b : Term δ} {ρ x y : Val δ} :
        Eval a ρ x → Eval b ρ y → Eval (.prim o a b) ρ (primV o x y)
    | ascribe {e T : Term δ} {ρ v t : Val δ} :
        Eval e ρ v → Eval T ρ t → Eval (.ascribe e T) ρ (fit t v)
    | define {v e : Term δ} {ρ x r : Val δ} :
        Eval v ρ x → Eval e (.pair x ρ) r → Eval (.define v e) ρ r
    | lam {D e : Term δ} {ρ d : Val δ} : Eval D ρ d → Eval (.lam D e) ρ (.clo d e ρ)
    /-- `A -> B` is the function with domain `A` that gives `B` whatever it is given. -/
    | arrow {a b : Term δ} {ρ x y : Val δ} :
        Eval a ρ x → Eval b ρ y → Eval (.arrow a b) ρ (.clo x (.var 1) (.pair y .nothing))
    | app {f a : Term δ} {ρ fv av r : Val δ} :
        Eval f ρ fv → Eval a ρ av → Apply fv av r → Eval (.app f a) ρ r
    | fold {f a : Term δ} {ρ fv av r : Val δ} :
        Eval f ρ fv → Eval a ρ av → Fold fv av r → Eval (.fold f a) ρ r
    | moved {k : Int} {e : Term δ} {ρ v : Val δ} : Eval e ρ v → Eval (.moved k e) ρ (shiftV k v)
  /-- `Apply f a r`: `f a = r`. -/
  inductive Apply : Val δ → Val δ → Val δ → Prop
    /-- A function runs on the part of the argument that fits its domain. -/
    | fn {f a r : Val δ} : f.isFun = true → Run f (fit f.dom a) r → Apply f a r
    /-- Functions side by side or as alternatives: each is applied. -/
    | pair {u v a x y : Val δ} : Apply u a x → Apply v a y → Apply (.pair u v) a (.pair x y)
    | nothing {a : Val δ} : Apply .nothing a .nothing
    | leaf {d : δ} {a : Val δ} : Apply (.leaf d) a .nothing
    | box {u a : Val δ} : Apply (.box u) a .nothing
  /-- `Run f p r`: the function `f` on a parameter `p` that fits its domain. -/
  inductive Run : Val δ → Val δ → Val δ → Prop
    /-- Nothing fitted: `!`. -/
    | clo_none {d : Val δ} {e : Term δ} {ρ : Val δ} : Run (.clo d e ρ) .nothing .nothing
    /-- The body, with the parameter in front of the environment. -/
    | clo {d : Val δ} {e : Term δ} {ρ p r : Val δ} :
        p ≠ .nothing → Eval e (.pair p ρ) r → Run (.clo d e ρ) p r
    /-- A restricted function: apply it, ask the type for the type of the result, fit. -/
    | cast {g t p r s : Val δ} : Apply g p r → Run t p s → Run (.cast g t) p (fit s r)
    | other {t p : Val δ} : t.isFun = false → Run t p .nothing
  /-- `Fold f v r`: `fold f v = r`. A box is folded inside and then given to `f`. -/
  inductive Fold : Val δ → Val δ → Val δ → Prop
    | box {f u x r : Val δ} : Fold f u x → Apply f (.box x) r → Fold f (.box u) r
    | pair {f u v x y : Val δ} : Fold f u x → Fold f v y → Fold f (.pair u v) (.pair x y)
    | other {f v : Val δ} : (∀ u, v ≠ .box u) → (∀ a b, v ≠ .pair a b) → Fold f v v
end

/-! ## Running commutes with moving levels -/

mutual
  /-- A term moved `k` levels, in the environment moved `k` levels, has the result moved `k`
  levels. With `k = 1`: running a program one level up gives the lift of its result. -/
  theorem Eval.shift (k : Int) {e : Term δ} {ρ r : Val δ} (h : Eval e ρ r) :
      Eval (e.shift k) (shiftV k ρ) (shiftV k r) :=
    match e, ρ, r, h with
    | _, _, _, .var i ρ => by rw [← lookup_shiftV]; exact Eval.var i _
    | _, _, _, .leaf d ρ => Eval.leaf _ _
    | _, _, _, .pair h₁ h₂ => Eval.pair (Eval.shift k h₁) (Eval.shift k h₂)
    | _, _, _, .fst h₁ => by rw [← fst_shiftV]; exact Eval.fst (Eval.shift k h₁)
    | _, _, _, .snd h₁ => by rw [← snd_shiftV]; exact Eval.snd (Eval.shift k h₁)
    | _, _, _, .box h₁ => Eval.box (Eval.shift k h₁)
    | _, _, _, .unbox h₁ => by rw [← unbox_shiftV]; exact Eval.unbox (Eval.shift k h₁)
    | _, _, _, .prim h₁ h₂ => by
      rw [← primV_shiftV]; exact Eval.prim (Eval.shift k h₁) (Eval.shift k h₂)
    | _, _, _, .ascribe h₁ h₂ => by
      rw [← fit_shiftV]; exact Eval.ascribe (Eval.shift k h₁) (Eval.shift k h₂)
    | _, _, _, .define h₁ h₂ => Eval.define (Eval.shift k h₁) (Eval.shift k h₂)
    | _, _, _, .lam h₁ => Eval.lam (Eval.shift k h₁)
    | _, _, _, .arrow h₁ h₂ => Eval.arrow (Eval.shift k h₁) (Eval.shift k h₂)
    | _, _, _, .app h₁ h₂ h₃ => Eval.app (Eval.shift k h₁) (Eval.shift k h₂) (Apply.shift k h₃)
    | _, _, _, .fold h₁ h₂ h₃ => Eval.fold (Eval.shift k h₁) (Eval.shift k h₂) (Fold.shift k h₃)
    | _, _, _, .moved (k := i) (v := v) h₁ => by
      have e : shiftV k (shiftV i v) = shiftV i (shiftV k v) := by
        rw [shiftV_shiftV, shiftV_shiftV, Int.add_comm]
      rw [e]; exact Eval.moved (Eval.shift k h₁)
  termination_by structural h
  theorem Apply.shift (k : Int) {f a r : Val δ} (h : Apply f a r) :
      Apply (shiftV k f) (shiftV k a) (shiftV k r) :=
    match f, a, r, h with
    | _, _, _, .fn hf h₁ =>
      Apply.fn (by rw [isFun_shiftV]; exact hf)
        (by rw [dom_shiftV, fit_shiftV]; exact Run.shift k h₁)
    | _, _, _, .pair h₁ h₂ => Apply.pair (Apply.shift k h₁) (Apply.shift k h₂)
    | _, _, _, .nothing => Apply.nothing
    | _, _, _, .leaf => Apply.leaf
    | _, _, _, .box => Apply.box
  termination_by structural h
  theorem Run.shift (k : Int) {f p r : Val δ} (h : Run f p r) :
      Run (shiftV k f) (shiftV k p) (shiftV k r) :=
    match f, p, r, h with
    | _, _, _, .clo_none => Run.clo_none
    | _, _, _, .clo hne h₁ =>
      Run.clo (fun e => hne (shiftV_eq_nothing.mp e)) (Eval.shift k h₁)
    | _, _, _, .cast h₁ h₂ => by
      rw [← fit_shiftV]; exact Run.cast (Apply.shift k h₁) (Run.shift k h₂)
    | _, _, _, .other h₁ => Run.other (by rw [isFun_shiftV]; exact h₁)
  termination_by structural h
  theorem Fold.shift (k : Int) {f v r : Val δ} (h : Fold f v r) :
      Fold (shiftV k f) (shiftV k v) (shiftV k r) :=
    match f, v, r, h with
    | _, _, _, .box h₁ h₂ => Fold.box (Fold.shift k h₁) (Apply.shift k h₂)
    | _, _, _, .pair h₁ h₂ => Fold.pair (Fold.shift k h₁) (Fold.shift k h₂)
    | _, _, _, .other (v := v) h₁ h₂ =>
      Fold.other
        (fun u e => h₁ (shiftV (-k) u) (by rw [shiftV_eq_iff.mp e]; rfl))
        (fun a b e => h₂ (shiftV (-k) a) (shiftV (-k) b) (by rw [shiftV_eq_iff.mp e]; rfl))
  termination_by structural h
end

/-- Running moved values, moved back, is running the values. -/
theorem Run.unshift {k : Int} {f p s : Val δ} (h : Run (shiftV k f) p s) :
    Run f (shiftV (-k) p) (shiftV (-k) s) := by
  have h' := Run.shift (-k) h
  rwa [shiftV_cancel] at h'

theorem Apply.unshift {k : Int} {f a r : Val δ} (h : Apply (shiftV k f) a r) :
    Apply f (shiftV (-k) a) (shiftV (-k) r) := by
  have h' := Apply.shift (-k) h
  rwa [shiftV_cancel] at h'

/-! ## Good values -/

/-- `Good v P`: `v` is a good value, and used as a type its members are the values in `P`. -/
inductive Good : Val δ → (Val δ → Prop) → Prop
  | nothing : Good .nothing (fun w => w = .nothing)
  | leaf (d : δ) : Good (.leaf d) (fun w => w = .nothing ∨ ∃ d', w = .leaf d')
  | pair {σ ρ : Val δ} {P Q : Val δ → Prop} : Good σ P → Good ρ Q →
      Good (.pair σ ρ) (fun w => w = .nothing ∨ ∃ a b, w = .pair a b ∧ P a ∧ Q b)
  | box {σ : Val δ} {P : Val δ → Prop} : Good σ P →
      Good (.box σ) (fun w => w = .nothing ∨ ∃ a, w = .box a ∧ P a)
  /-- A function: its domain is good with members `PA`; on each of them it has a result; each
  result `s` is good with members `PB p s`. Its members are the functions restricted to it that
  have a result on every member of the domain, which fitted to `s` is a member of `s`. -/
  | fn {f : Val δ} {PA : Val δ → Prop} {PB : Val δ → Val δ → Val δ → Prop} :
      f.isFun = true → Good f.dom PA → (∀ p, PA p → ∃ s, Run f p s) →
      (∀ p s, PA p → Run f p s → Good s (PB p s)) →
      Good f (fun w => w = .nothing ∨ ∃ g, w = .cast g f ∧
        ∀ b, PA b → (∃ r, Apply g b r) ∧ ∀ r s, Apply g b r → Run f b s → PB b s (fit s r))

/-- `v` is a good value. -/
def IsGood (v : Val δ) : Prop := ∃ P, Good v P

/-- Nothing is a member of every type. -/
theorem members_nothing {v : Val δ} {P : Val δ → Prop} (h : Good v P) : P .nothing := by
  cases h <;> first | rfl | exact Or.inl rfl

/-- A member of a type is nothing or of the type's kind. -/
theorem members_shape {σ : Val δ} {P : Val δ → Prop} (h : Good σ P) {b : Val δ} (hb : P b) :
    b = .nothing ∨ shape b = shape σ := by
  cases h with
  | nothing => exact Or.inl hb
  | leaf d =>
    rcases hb with rfl | ⟨d', rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  | pair _ _ =>
    rcases hb with rfl | ⟨a, b, rfl, _, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  | box _ =>
    rcases hb with rfl | ⟨a, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  | fn hf _ _ _ =>
    rcases hb with rfl | ⟨g, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr (by rw [shape_fun hf]; rfl)

/-- A member of a type, fitted at a type of another kind, is nothing, which is a member. -/
theorem fit_mismatch {σ τ : Val δ} {P Q : Val δ → Prop} (hσ : Good σ P) (hτ : Good τ Q)
    (h : shape σ ≠ shape τ) {b : Val δ} (hb : P b) : Q (fit τ b) := by
  rcases members_shape hσ hb with rfl | hs
  · rw [fit_nothing]; exact members_nothing hτ
  · rw [fit_shape_ne (by rw [hs]; exact fun e => h e.symm)]; exact members_nothing hτ

/-- A function restricted to one type, fitted at another function type, is a member of it,
when members of the domains and of the result types refit. -/
theorem refit_fn {u w : Val δ} {PA QA : Val δ → Prop} {PB QB : Val δ → Val δ → Val δ → Prop}
    (hw : w.isFun = true) (totu : ∀ p, PA p → ∃ s, Run u p s)
    (hdom : ∀ d, QA d → PA (fit u.dom d))
    (hres : ∀ d s sw, QA d → Run u (fit u.dom d) s → Run w d sw →
      ∀ x, PB (fit u.dom d) s x → QB d sw (fit sw x))
    {b : Val δ}
    (hb : b = .nothing ∨ ∃ g, b = .cast g u ∧
      ∀ x, PA x → (∃ r, Apply g x r) ∧ ∀ r s, Apply g x r → Run u x s → PB x s (fit s r)) :
    fit w b = .nothing ∨ ∃ g, fit w b = .cast g w ∧
      ∀ d, QA d → (∃ r, Apply g d r) ∧ ∀ r s, Apply g d r → Run w d s → QB d s (fit s r) := by
  rcases hb with rfl | ⟨g, rfl, hg⟩
  · exact Or.inl (fit_nothing w)
  · refine Or.inr ⟨.cast g u, fit_fun_fun hw rfl, fun d hd => ?_⟩
    have hd' := hdom d hd
    obtain ⟨r₀, hr₀⟩ := (hg _ hd').1
    obtain ⟨s, hs⟩ := totu _ hd'
    refine ⟨⟨_, Apply.fn rfl (Run.cast hr₀ hs)⟩, fun r sw hr hsw => ?_⟩
    cases hr with
    | fn _ hrun =>
      cases hrun with
      | cast h₁ h₂ => exact hres d _ sw hd h₂ hsw _ ((hg _ hd').2 _ _ h₁ h₂)
      | other h => simp [Val.isFun] at h

/-- A member of one good type, fitted at another, is a member of that one; and back. -/
theorem refit {σ : Val δ} {P : Val δ → Prop} (hσ : Good σ P) :
    ∀ {τ : Val δ} {Q : Val δ → Prop}, Good τ Q →
      (∀ b, P b → Q (fit τ b)) ∧ (∀ b, Q b → P (fit σ b)) := by
  induction hσ with
  | nothing =>
    intro τ Q hτ
    exact ⟨fun b hb => by rw [show b = .nothing from hb, fit_nothing]; exact members_nothing hτ,
      fun b _ => fit_at_nothing b⟩
  | leaf d =>
    intro τ Q hτ
    cases hτ with
    | leaf d' =>
      exact ⟨fun b hb => by
          rcases hb with rfl | ⟨x, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨x, rfl⟩,
        fun b hb => by
          rcases hb with rfl | ⟨x, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨x, rfl⟩⟩
    | nothing =>
      exact ⟨fun b hb => fit_mismatch (.leaf d) .nothing (by simp [shape]) hb,
        fun b hb => fit_mismatch .nothing (.leaf d) (by simp [shape]) hb⟩
    | pair h₁ h₂ =>
      exact ⟨fun b hb => fit_mismatch (.leaf d) (.pair h₁ h₂) (by simp [shape]) hb,
        fun b hb => fit_mismatch (.pair h₁ h₂) (.leaf d) (by simp [shape]) hb⟩
    | box h₁ =>
      exact ⟨fun b hb => fit_mismatch (.leaf d) (.box h₁) (by simp [shape]) hb,
        fun b hb => fit_mismatch (.box h₁) (.leaf d) (by simp [shape]) hb⟩
    | fn hw hd ht hy =>
      exact ⟨fun b hb =>
          fit_mismatch (.leaf d) (.fn hw hd ht hy) (by rw [shape_fun hw]; simp [shape]) hb,
        fun b hb =>
          fit_mismatch (.fn hw hd ht hy) (.leaf d) (by rw [shape_fun hw]; simp [shape]) hb⟩
  | pair g₁ g₂ ih₁ ih₂ =>
    intro τ Q hτ
    cases hτ with
    | pair h₁ h₂ =>
      exact ⟨fun b hb => by
          rcases hb with rfl | ⟨x, y, rfl, hx, hy⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨_, _, rfl, (ih₁ h₁).1 x hx, (ih₂ h₂).1 y hy⟩,
        fun b hb => by
          rcases hb with rfl | ⟨x, y, rfl, hx, hy⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨_, _, rfl, (ih₁ h₁).2 x hx, (ih₂ h₂).2 y hy⟩⟩
    | nothing =>
      exact ⟨fun b hb => fit_mismatch (.pair g₁ g₂) .nothing (by simp [shape]) hb,
        fun b hb => fit_mismatch .nothing (.pair g₁ g₂) (by simp [shape]) hb⟩
    | leaf d =>
      exact ⟨fun b hb => fit_mismatch (.pair g₁ g₂) (.leaf d) (by simp [shape]) hb,
        fun b hb => fit_mismatch (.leaf d) (.pair g₁ g₂) (by simp [shape]) hb⟩
    | box h₁ =>
      exact ⟨fun b hb => fit_mismatch (.pair g₁ g₂) (.box h₁) (by simp [shape]) hb,
        fun b hb => fit_mismatch (.box h₁) (.pair g₁ g₂) (by simp [shape]) hb⟩
    | fn hw hd ht hy =>
      exact ⟨fun b hb =>
          fit_mismatch (.pair g₁ g₂) (.fn hw hd ht hy) (by rw [shape_fun hw]; simp [shape]) hb,
        fun b hb =>
          fit_mismatch (.fn hw hd ht hy) (.pair g₁ g₂) (by rw [shape_fun hw]; simp [shape]) hb⟩
  | box g₁ ih₁ =>
    intro τ Q hτ
    cases hτ with
    | box h₁ =>
      exact ⟨fun b hb => by
          rcases hb with rfl | ⟨x, rfl, hx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨_, rfl, (ih₁ h₁).1 x hx⟩,
        fun b hb => by
          rcases hb with rfl | ⟨x, rfl, hx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨_, rfl, (ih₁ h₁).2 x hx⟩⟩
    | nothing =>
      exact ⟨fun b hb => fit_mismatch (.box g₁) .nothing (by simp [shape]) hb,
        fun b hb => fit_mismatch .nothing (.box g₁) (by simp [shape]) hb⟩
    | leaf d =>
      exact ⟨fun b hb => fit_mismatch (.box g₁) (.leaf d) (by simp [shape]) hb,
        fun b hb => fit_mismatch (.leaf d) (.box g₁) (by simp [shape]) hb⟩
    | pair h₁ h₂ =>
      exact ⟨fun b hb => fit_mismatch (.box g₁) (.pair h₁ h₂) (by simp [shape]) hb,
        fun b hb => fit_mismatch (.pair h₁ h₂) (.box g₁) (by simp [shape]) hb⟩
    | fn hw hd ht hy =>
      exact ⟨fun b hb =>
          fit_mismatch (.box g₁) (.fn hw hd ht hy) (by rw [shape_fun hw]; simp [shape]) hb,
        fun b hb =>
          fit_mismatch (.fn hw hd ht hy) (.box g₁) (by rw [shape_fun hw]; simp [shape]) hb⟩
  | @fn u PA PB hu hudom totu tyu ihdom ihres =>
    intro τ Q hτ
    cases hτ with
    | @fn w QA QB hw hwdom totw tyw =>
      exact ⟨fun b hb =>
          refit_fn hw totu (fun d hd => (ihdom hwdom).2 d hd)
            (fun d s sw hd hs hsw x hx =>
              (ihres _ s ((ihdom hwdom).2 d hd) hs (tyw d sw hd hsw)).1 x hx) hb,
        fun b hb =>
          refit_fn hu totw (fun d hd => (ihdom hwdom).1 d hd)
            (fun d s sw hd hs hsw x hx =>
              (ihres d sw hd hsw (tyw _ s ((ihdom hwdom).1 d hd) hs)).2 x hx) hb⟩
    | nothing =>
      exact ⟨fun b hb =>
          fit_mismatch (.fn hu hudom totu tyu) .nothing (by rw [shape_fun hu]; simp [shape]) hb,
        fun b hb =>
          fit_mismatch .nothing (.fn hu hudom totu tyu) (by rw [shape_fun hu]; simp [shape]) hb⟩
    | leaf d =>
      exact ⟨fun b hb =>
          fit_mismatch (.fn hu hudom totu tyu) (.leaf d) (by rw [shape_fun hu]; simp [shape]) hb,
        fun b hb =>
          fit_mismatch (.leaf d) (.fn hu hudom totu tyu) (by rw [shape_fun hu]; simp [shape]) hb⟩
    | pair h₁ h₂ =>
      exact ⟨fun b hb =>
          fit_mismatch (.fn hu hudom totu tyu) (.pair h₁ h₂)
            (by rw [shape_fun hu]; simp [shape]) hb,
        fun b hb =>
          fit_mismatch (.pair h₁ h₂) (.fn hu hudom totu tyu)
            (by rw [shape_fun hu]; simp [shape]) hb⟩
    | box h₁ =>
      exact ⟨fun b hb =>
          fit_mismatch (.fn hu hudom totu tyu) (.box h₁) (by rw [shape_fun hu]; simp [shape]) hb,
        fun b hb =>
          fit_mismatch (.box h₁) (.fn hu hudom totu tyu) (by rw [shape_fun hu]; simp [shape]) hb⟩

/-! ## Members are good, and good values fit -/

theorem isGood_nothing : IsGood (.nothing : Val δ) := ⟨_, .nothing⟩

theorem isGood_leaf (d : δ) : IsGood (.leaf d : Val δ) := ⟨_, .leaf d⟩

theorem isGood_pair {a b : Val δ} (ha : IsGood a) (hb : IsGood b) : IsGood (.pair a b) := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact ⟨_, .pair ha hb⟩

theorem isGood_box {a : Val δ} (ha : IsGood a) : IsGood (.box a) := by
  obtain ⟨_, ha⟩ := ha
  exact ⟨_, .box ha⟩

/-- A function is good when its domain is, it has a result on every member of its domain, and
those results are good. -/
theorem isGood_fn {f : Val δ} (hf : f.isFun = true) {PA : Val δ → Prop} (hdom : Good f.dom PA)
    (tot : ∀ p, PA p → ∃ s, Run f p s) (ty : ∀ p s, PA p → Run f p s → IsGood s) : IsGood f := by
  classical
  let PB : Val δ → Val δ → Val δ → Prop := fun _ s =>
    if h : IsGood s then Classical.choose h else fun _ => False
  refine ⟨_, Good.fn (PB := PB) hf hdom tot fun p s hp hs => ?_⟩
  have h := ty p s hp hs
  show Good s (if h : IsGood s then Classical.choose h else fun _ => False)
  split
  · exact Classical.choose_spec _
  · contradiction

/-- A member of a good type is a good value. -/
theorem members_good {τ : Val δ} {P : Val δ → Prop} (h : Good τ P) : ∀ w, P w → IsGood w := by
  induction h with
  | nothing => intro w hw; rw [show w = .nothing from hw]; exact isGood_nothing
  | leaf d =>
    intro w hw
    rcases hw with rfl | ⟨d', rfl⟩
    · exact isGood_nothing
    · exact isGood_leaf d'
  | pair _ _ ih₁ ih₂ =>
    intro w hw
    rcases hw with rfl | ⟨a, b, rfl, ha, hb⟩
    · exact isGood_nothing
    · exact isGood_pair (ih₁ a ha) (ih₂ b hb)
  | box _ ih =>
    intro w hw
    rcases hw with rfl | ⟨a, rfl, ha⟩
    · exact isGood_nothing
    · exact isGood_box (ih a ha)
  | @fn f PA PB hf hdom tot ty _ ihres =>
    intro w hw
    rcases hw with rfl | ⟨g, rfl, hg⟩
    · exact isGood_nothing
    · refine isGood_fn (f := .cast g f) rfl (PA := PA) hdom ?_ ?_
      · intro p hp
        obtain ⟨r, hr⟩ := (hg p hp).1
        obtain ⟨s, hs⟩ := tot p hp
        exact ⟨_, Run.cast hr hs⟩
      · intro p s' hp hrun
        cases hrun with
        | cast hr hs => exact ihres p _ hp hs _ ((hg p hp).2 _ _ hr hs)
        | other h => simp [Val.isFun] at h

/-- A good value, fitted at a good type, is a member of it. -/
theorem good_fits {v : Val δ} {P : Val δ → Prop} (hv : Good v P) :
    ∀ {τ : Val δ} {Q : Val δ → Prop}, Good τ Q → Q (fit τ v) := by
  induction hv with
  | nothing => intro τ Q hτ; rw [fit_nothing]; exact members_nothing hτ
  | leaf d => intro τ Q hτ; exact (refit (.leaf d) hτ).1 _ (Or.inr ⟨d, rfl⟩)
  | pair g₁ g₂ ih₁ ih₂ =>
    intro τ Q hτ
    cases hτ with
    | pair h₁ h₂ => exact Or.inr ⟨_, _, rfl, ih₁ h₁, ih₂ h₂⟩
    | nothing => rfl
    | leaf _ => exact Or.inl rfl
    | box _ => exact Or.inl rfl
    | fn hw _ _ _ => exact Or.inl (fit_shape_ne (by rw [shape_fun hw]; simp [shape]))
  | box g₁ ih₁ =>
    intro τ Q hτ
    cases hτ with
    | box h₁ => exact Or.inr ⟨_, rfl, ih₁ h₁⟩
    | nothing => rfl
    | leaf _ => exact Or.inl rfl
    | pair _ _ => exact Or.inl rfl
    | fn hw _ _ _ => exact Or.inl (fit_shape_ne (by rw [shape_fun hw]; simp [shape]))
  | @fn f PA PB hf hdom tot ty _ ihres =>
    intro τ Q hτ
    cases hτ with
    | @fn w QA QB hw hwdom totw tyw =>
      rw [fit_fun_fun hw hf]
      refine Or.inr ⟨f, rfl, fun b hb => ?_⟩
      have hb' : PA (fit f.dom b) := (refit hwdom hdom).1 b hb
      obtain ⟨r, hr⟩ := tot _ hb'
      refine ⟨⟨r, Apply.fn hf hr⟩, fun r' s hr' hs => ?_⟩
      cases hr' with
      | fn _ hrun => exact ihres _ _ hb' hrun (tyw b s hb hs)
      | pair _ _ => simp [Val.isFun] at hf
      | nothing => simp [Val.isFun] at hf
      | leaf => simp [Val.isFun] at hf
      | box => simp [Val.isFun] at hf
    | nothing => exact fit_at_nothing f
    | leaf _ => exact Or.inl (fit_shape_ne (by rw [shape_fun hf]; simp [shape]))
    | pair _ _ => exact Or.inl (fit_shape_ne (by rw [shape_fun hf]; simp [shape]))
    | box _ => exact Or.inl (fit_shape_ne (by rw [shape_fun hf]; simp [shape]))

/-- A good value fitted at a good type is a good value. -/
theorem isGood_fit {t v : Val δ} (ht : IsGood t) (hv : IsGood v) : IsGood (fit t v) := by
  obtain ⟨_, ht⟩ := ht
  obtain ⟨_, hv⟩ := hv
  exact members_good ht _ (good_fits hv ht)

theorem isGood_pair_inv {a b : Val δ} (h : IsGood (.pair a b)) : IsGood a ∧ IsGood b := by
  obtain ⟨_, h⟩ := h
  cases h with
  | pair h₁ h₂ => exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩
  | fn hf _ _ _ => simp [Val.isFun] at hf

theorem isGood_box_inv {a : Val δ} (h : IsGood (.box a)) : IsGood a := by
  obtain ⟨_, h⟩ := h
  cases h with
  | box h₁ => exact ⟨_, h₁⟩
  | fn hf _ _ _ => simp [Val.isFun] at hf

theorem isGood_fst {v : Val δ} (h : IsGood v) : IsGood v.fst := by
  cases v with
  | pair a b => exact (isGood_pair_inv h).1
  | _ => exact isGood_nothing

theorem isGood_snd {v : Val δ} (h : IsGood v) : IsGood v.snd := by
  cases v with
  | pair a b => exact (isGood_pair_inv h).2
  | _ => exact isGood_nothing

theorem isGood_unbox {v : Val δ} (h : IsGood v) : IsGood v.unbox := by
  cases v with
  | box a => exact isGood_box_inv h
  | _ => exact isGood_nothing

theorem isGood_prim (o : δ → δ → δ) (x y : Val δ) : IsGood (primV o x y) := by
  cases x <;> cases y <;> first | exact isGood_leaf _ | exact isGood_nothing

theorem isGood_lookup : ∀ (ρ : Val δ) (i : Nat), IsGood ρ → IsGood (lookup ρ i)
  | .pair _ _, 0, h => (isGood_pair_inv h).1
  | .pair _ ρ, i + 1, h => isGood_lookup ρ i (isGood_pair_inv h).2
  | .nothing, _, _ => isGood_nothing
  | .leaf _, _, _ => isGood_nothing
  | .box _, _, _ => isGood_nothing
  | .clo _ _ _, _, _ => isGood_nothing
  | .cast _ _, _, _ => isGood_nothing

/-! ## A good value moved is good -/

/-- A good value moved `k` levels is good, and its members are the members moved. -/
theorem good_shift (k : Int) {v : Val δ} {P : Val δ → Prop} (h : Good v P) :
    Good (shiftV k v) (fun w => P (shiftV (-k) w)) := by
  induction h with
  | nothing =>
    have e : (fun w : Val δ => shiftV (-k) w = .nothing) = fun w => w = .nothing :=
      funext fun w => propext shiftV_eq_nothing
    show Good Val.nothing (fun w => shiftV (-k) w = .nothing)
    rw [e]; exact Good.nothing
  | leaf d =>
    have e : (fun w : Val δ => shiftV (-k) w = .nothing ∨ ∃ d', shiftV (-k) w = .leaf d')
        = fun w => w = .nothing ∨ ∃ d', w = .leaf d' := by
      funext w; apply propext; constructor
      · rintro (h | ⟨d', h⟩)
        · exact Or.inl (shiftV_eq_nothing.mp h)
        · exact Or.inr ⟨_, by rw [shiftV_eq_iff.mp h]; rfl⟩
      · rintro (rfl | ⟨d', rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨_, rfl⟩
    show Good (Val.leaf (Levels.sh k d)) _
    rw [e]; exact Good.leaf _
  | @pair σ ρ P Q _ _ ih₁ ih₂ =>
    have e : (fun w : Val δ => shiftV (-k) w = .nothing ∨
          ∃ a b, shiftV (-k) w = .pair a b ∧ P a ∧ Q b)
        = fun w => w = .nothing ∨
          ∃ a b, w = .pair a b ∧ P (shiftV (-k) a) ∧ Q (shiftV (-k) b) := by
      funext w; apply propext; constructor
      · rintro (h | ⟨a, b, h, ha, hb⟩)
        · exact Or.inl (shiftV_eq_nothing.mp h)
        · refine Or.inr ⟨shiftV k a, shiftV k b, ?_, ?_, ?_⟩
          · rw [shiftV_eq_iff.mp h, Int.neg_neg]; rfl
          · rw [shiftV_cancel]; exact ha
          · rw [shiftV_cancel]; exact hb
      · rintro (rfl | ⟨a, b, rfl, ha, hb⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨_, _, rfl, ha, hb⟩
    show Good (Val.pair (shiftV k σ) (shiftV k ρ)) _
    rw [e]; exact Good.pair ih₁ ih₂
  | @box σ P _ ih =>
    have e : (fun w : Val δ => shiftV (-k) w = .nothing ∨ ∃ a, shiftV (-k) w = .box a ∧ P a)
        = fun w => w = .nothing ∨ ∃ a, w = .box a ∧ P (shiftV (-k) a) := by
      funext w; apply propext; constructor
      · rintro (h | ⟨a, h, ha⟩)
        · exact Or.inl (shiftV_eq_nothing.mp h)
        · refine Or.inr ⟨shiftV k a, ?_, ?_⟩
          · rw [shiftV_eq_iff.mp h, Int.neg_neg]; rfl
          · rw [shiftV_cancel]; exact ha
      · rintro (rfl | ⟨a, rfl, ha⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨_, rfl, ha⟩
    show Good (Val.box (shiftV k σ)) _
    rw [e]; exact Good.box ih
  | @fn f PA PB hf hdom tot ty ihdom ihres =>
    have hgood : Good (shiftV k f) _ :=
      Good.fn (f := shiftV k f) (PA := fun p => PA (shiftV (-k) p))
        (PB := fun p s w => PB (shiftV (-k) p) (shiftV (-k) s) (shiftV (-k) w))
        (by rw [isFun_shiftV]; exact hf)
        (by rw [dom_shiftV]; exact ihdom)
        (fun p hp => by
          obtain ⟨s, hs⟩ := tot _ hp
          have hs' := Run.shift k hs
          rw [shiftV_cancel'] at hs'
          exact ⟨_, hs'⟩)
        (fun p s hp hs => by
          have h' := ihres _ _ hp (Run.unshift hs)
          rwa [shiftV_cancel'] at h')
    have e : (fun w : Val δ => shiftV (-k) w = .nothing ∨ ∃ g, shiftV (-k) w = .cast g f ∧
          ∀ b, PA b → (∃ r, Apply g b r) ∧
            ∀ r s, Apply g b r → Run f b s → PB b s (fit s r))
        = fun w => w = .nothing ∨ ∃ g, w = .cast g (shiftV k f) ∧
          ∀ b, PA (shiftV (-k) b) → (∃ r, Apply g b r) ∧
            ∀ r s, Apply g b r → Run (shiftV k f) b s →
              PB (shiftV (-k) b) (shiftV (-k) s) (shiftV (-k) (fit s r)) := by
      funext w; apply propext; constructor
      · rintro (h | ⟨g, h, hg⟩)
        · exact Or.inl (shiftV_eq_nothing.mp h)
        · refine Or.inr ⟨shiftV k g, ?_, fun b hb => ?_⟩
          · rw [shiftV_eq_iff.mp h, Int.neg_neg]; rfl
          · obtain ⟨⟨r, hr⟩, hall⟩ := hg _ hb
            constructor
            · have hr' := Apply.shift k hr
              rw [shiftV_cancel'] at hr'
              exact ⟨_, hr'⟩
            · intro r' s' hr' hs'
              have h₁ := hall _ _ (Apply.unshift hr') (Run.unshift hs')
              rwa [fit_shiftV] at h₁
      · rintro (rfl | ⟨g, rfl, hg⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨shiftV (-k) g, ?_, fun b hb => ?_⟩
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
              have h₁ := hall _ _ hr'' (Run.shift k hs')
              rwa [shiftV_cancel, shiftV_cancel, fit_shiftV, shiftV_cancel] at h₁
    rw [e]; exact hgood

theorem isGood_shift (k : Int) {v : Val δ} (h : IsGood v) : IsGood (shiftV k v) := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, good_shift k h⟩

/-! ## Applying and folding -/

/-- A good function applied to a good argument has a result, and its results are good. -/
theorem apply_fun_total {f : Val δ} (hf : f.isFun = true) (hg : IsGood f) {a : Val δ}
    (ha : IsGood a) : (∃ r, Apply f a r) ∧ ∀ r, Apply f a r → IsGood r := by
  obtain ⟨_, hg⟩ := hg
  obtain ⟨_, ha⟩ := ha
  cases hg with
  | fn _ hdom tot ty =>
    have hp := good_fits ha hdom
    obtain ⟨r, hr⟩ := tot _ hp
    refine ⟨⟨r, Apply.fn hf hr⟩, fun r' hr' => ?_⟩
    cases hr' with
    | fn _ hrun => exact ⟨_, ty _ _ hp hrun⟩
    | pair _ _ => simp [Val.isFun] at hf
    | nothing => simp [Val.isFun] at hf
    | leaf => simp [Val.isFun] at hf
    | box => simp [Val.isFun] at hf
  | nothing => simp [Val.isFun] at hf
  | leaf _ => simp [Val.isFun] at hf
  | pair _ _ => simp [Val.isFun] at hf
  | box _ => simp [Val.isFun] at hf

/-- Any good value applied to a good argument has a result, and its results are good. -/
theorem apply_total : ∀ (f : Val δ), IsGood f → ∀ a : Val δ, IsGood a →
    (∃ r, Apply f a r) ∧ ∀ r, Apply f a r → IsGood r
  | .nothing, _, _, _ =>
    ⟨⟨_, Apply.nothing⟩, fun _ h => by
      cases h with
      | nothing => exact isGood_nothing
      | fn hf _ => simp [Val.isFun] at hf⟩
  | .leaf _, _, _, _ =>
    ⟨⟨_, Apply.leaf⟩, fun _ h => by
      cases h with
      | leaf => exact isGood_nothing
      | fn hf _ => simp [Val.isFun] at hf⟩
  | .box _, _, _, _ =>
    ⟨⟨_, Apply.box⟩, fun _ h => by
      cases h with
      | box => exact isGood_nothing
      | fn hf _ => simp [Val.isFun] at hf⟩
  | .pair u v, hs, a, ha => by
    obtain ⟨⟨x, hx⟩, hxs⟩ := apply_total u (isGood_pair_inv hs).1 a ha
    obtain ⟨⟨y, hy⟩, hys⟩ := apply_total v (isGood_pair_inv hs).2 a ha
    refine ⟨⟨_, Apply.pair hx hy⟩, fun r h => ?_⟩
    cases h with
    | pair h₁ h₂ => exact isGood_pair (hxs _ h₁) (hys _ h₂)
    | fn hf _ => simp [Val.isFun] at hf
  | .clo _ _ _, hs, _, ha => apply_fun_total rfl hs ha
  | .cast _ _, hs, _, ha => apply_fun_total rfl hs ha

/-- Folding a good value with a good function has a result, and its results are good. -/
theorem fold_total {f : Val δ} (hf : IsGood f) : ∀ v : Val δ, IsGood v →
    (∃ r, Fold f v r) ∧ ∀ r, Fold f v r → IsGood r
  | .box u, hv => by
    obtain ⟨⟨x, hx⟩, hxs⟩ := fold_total hf u (isGood_box_inv hv)
    obtain ⟨⟨r, hr⟩, _⟩ := apply_total f hf (.box x) (isGood_box (hxs x hx))
    refine ⟨⟨r, Fold.box hx hr⟩, fun r' h => ?_⟩
    cases h with
    | box h₁ h₂ => exact (apply_total f hf _ (isGood_box (hxs _ h₁))).2 _ h₂
    | other h₁ _ => exact (h₁ u rfl).elim
  | .pair u v, hv => by
    obtain ⟨⟨x, hx⟩, hxs⟩ := fold_total hf u (isGood_pair_inv hv).1
    obtain ⟨⟨y, hy⟩, hys⟩ := fold_total hf v (isGood_pair_inv hv).2
    refine ⟨⟨_, Fold.pair hx hy⟩, fun r h => ?_⟩
    cases h with
    | pair h₁ h₂ => exact isGood_pair (hxs _ h₁) (hys _ h₂)
    | other _ h₂ => exact (h₂ u v rfl).elim
  | .nothing, hv =>
    ⟨⟨_, Fold.other (fun _ h => by cases h) (fun _ _ h => by cases h)⟩,
      fun _ h => by cases h; exact hv⟩
  | .leaf _, hv =>
    ⟨⟨_, Fold.other (fun _ h => by cases h) (fun _ _ h => by cases h)⟩,
      fun _ h => by cases h; exact hv⟩
  | .clo _ _ _, hv =>
    ⟨⟨_, Fold.other (fun _ h => by cases h) (fun _ _ h => by cases h)⟩,
      fun _ h => by cases h; exact hv⟩
  | .cast _ _, hv =>
    ⟨⟨_, Fold.other (fun _ h => by cases h) (fun _ _ h => by cases h)⟩,
      fun _ h => by cases h; exact hv⟩

/-! ## Every term has a result -/

/-- A closure is good when its domain is and its body, on every good parameter, has a result
and good results. -/
theorem isGood_clo {d : Val δ} {e : Term δ} {ρ : Val δ} (hd : IsGood d)
    (hbody : ∀ p, IsGood p →
      (∃ r, Eval e (.pair p ρ) r) ∧ ∀ r, Eval e (.pair p ρ) r → IsGood r) :
    IsGood (.clo d e ρ) := by
  obtain ⟨PA, hPA⟩ := hd
  refine isGood_fn (f := .clo d e ρ) rfl (PA := PA) hPA ?_ ?_
  · intro p hp
    by_cases h : p = .nothing
    · subst h; exact ⟨_, Run.clo_none⟩
    · obtain ⟨⟨r, hr⟩, _⟩ := hbody p (members_good hPA p hp)
      exact ⟨r, Run.clo h hr⟩
  · intro p s hp hrun
    cases hrun with
    | clo_none => exact isGood_nothing
    | clo _ h => exact (hbody p (members_good hPA p hp)).2 _ h
    | other h => simp [Val.isFun] at h

/-- A restricted function is good when the function and the type are. -/
theorem isGood_cast {g t : Val δ} (hg : IsGood g) (ht : IsGood t) : IsGood (.cast g t) := by
  by_cases hfun : t.isFun = true
  · obtain ⟨_, ht⟩ := ht
    cases ht with
    | @fn _ PA PB _ hdom tot ty =>
      refine isGood_fn (f := .cast g t) rfl (PA := PA) hdom ?_ ?_
      · intro p hp
        obtain ⟨⟨r, hr⟩, _⟩ := apply_total g hg p (members_good hdom p hp)
        obtain ⟨s, hs⟩ := tot p hp
        exact ⟨_, Run.cast hr hs⟩
      · intro p s' hp hrun
        cases hrun with
        | cast hr hs =>
          exact isGood_fit ⟨_, ty p _ hp hs⟩
            ((apply_total g hg p (members_good hdom p hp)).2 _ hr)
        | other h => simp [Val.isFun] at h
    | nothing => simp [Val.isFun] at hfun
    | leaf _ => simp [Val.isFun] at hfun
    | pair _ _ => simp [Val.isFun] at hfun
    | box _ => simp [Val.isFun] at hfun
  · have hfun' : t.isFun = false := by
      cases h : t.isFun with
      | true => exact (hfun h).elim
      | false => rfl
    have hd : t.dom = .nothing := by
      cases t <;> first | rfl | simp [Val.isFun] at hfun'
    have hdom : Good (Val.cast g t).dom (fun w => w = .nothing) := by
      show Good t.dom _; rw [hd]; exact Good.nothing
    refine isGood_fn (f := .cast g t) rfl hdom ?_ ?_
    · intro p hp
      have hpg : IsGood p := by rw [show p = .nothing from hp]; exact isGood_nothing
      obtain ⟨⟨r, hr⟩, _⟩ := apply_total g hg p hpg
      exact ⟨_, Run.cast hr (Run.other hfun')⟩
    · intro p s' hp hrun
      have hpg : IsGood p := by rw [show p = .nothing from hp]; exact isGood_nothing
      cases hrun with
      | cast hr hs =>
        refine isGood_fit ?_ ((apply_total g hg p hpg).2 _ hr)
        cases hs with
        | other _ => exact isGood_nothing
        | clo_none => simp [Val.isFun] at hfun'
        | clo _ _ => simp [Val.isFun] at hfun'
        | cast _ _ => simp [Val.isFun] at hfun'
      | other h => simp [Val.isFun] at h

/-- In a good environment every term has a result, and its results are good. -/
theorem eval_total : ∀ (e : Term δ) (ρ : Val δ), IsGood ρ →
    (∃ r, Eval e ρ r) ∧ ∀ r, Eval e ρ r → IsGood r
  | .var i, ρ, hρ => ⟨⟨_, Eval.var i ρ⟩, fun _ h => by cases h; exact isGood_lookup ρ i hρ⟩
  | .leaf d, ρ, _ => ⟨⟨_, Eval.leaf d ρ⟩, fun _ h => by cases h; exact isGood_leaf d⟩
  | .pair a b, ρ, hρ => by
    obtain ⟨⟨x, hx⟩, hxs⟩ := eval_total a ρ hρ
    obtain ⟨⟨y, hy⟩, hys⟩ := eval_total b ρ hρ
    refine ⟨⟨_, Eval.pair hx hy⟩, fun r h => ?_⟩
    cases h with
    | pair h₁ h₂ => exact isGood_pair (hxs _ h₁) (hys _ h₂)
  | .fst e, ρ, hρ => by
    obtain ⟨⟨v, hv⟩, hvs⟩ := eval_total e ρ hρ
    refine ⟨⟨_, Eval.fst hv⟩, fun r h => ?_⟩
    cases h with
    | fst h₁ => exact isGood_fst (hvs _ h₁)
  | .snd e, ρ, hρ => by
    obtain ⟨⟨v, hv⟩, hvs⟩ := eval_total e ρ hρ
    refine ⟨⟨_, Eval.snd hv⟩, fun r h => ?_⟩
    cases h with
    | snd h₁ => exact isGood_snd (hvs _ h₁)
  | .box e, ρ, hρ => by
    obtain ⟨⟨v, hv⟩, hvs⟩ := eval_total e ρ hρ
    refine ⟨⟨_, Eval.box hv⟩, fun r h => ?_⟩
    cases h with
    | box h₁ => exact isGood_box (hvs _ h₁)
  | .unbox e, ρ, hρ => by
    obtain ⟨⟨v, hv⟩, hvs⟩ := eval_total e ρ hρ
    refine ⟨⟨_, Eval.unbox hv⟩, fun r h => ?_⟩
    cases h with
    | unbox h₁ => exact isGood_unbox (hvs _ h₁)
  | .prim o a b, ρ, hρ => by
    obtain ⟨⟨x, hx⟩, _⟩ := eval_total a ρ hρ
    obtain ⟨⟨y, hy⟩, _⟩ := eval_total b ρ hρ
    refine ⟨⟨_, Eval.prim hx hy⟩, fun r h => ?_⟩
    cases h with
    | prim _ _ => exact isGood_prim o _ _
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
  | .lam D e, ρ, hρ => by
    obtain ⟨⟨d, hd⟩, hds⟩ := eval_total D ρ hρ
    refine ⟨⟨_, Eval.lam hd⟩, fun r h => ?_⟩
    cases h with
    | lam h₁ =>
      exact isGood_clo (hds _ h₁) fun p hp => eval_total e (.pair p ρ) (isGood_pair hp hρ)
  | .arrow a b, ρ, hρ => by
    obtain ⟨⟨x, hx⟩, hxs⟩ := eval_total a ρ hρ
    obtain ⟨⟨y, hy⟩, hys⟩ := eval_total b ρ hρ
    refine ⟨⟨_, Eval.arrow hx hy⟩, fun r h => ?_⟩
    cases h with
    | arrow h₁ h₂ =>
      exact isGood_clo (hxs _ h₁) fun p _ =>
        ⟨⟨_, Eval.var 1 _⟩, fun r' h' => by cases h'; exact hys _ h₂⟩
  | .app f a, ρ, hρ => by
    obtain ⟨⟨fv, hf⟩, hfs⟩ := eval_total f ρ hρ
    obtain ⟨⟨av, ha⟩, has⟩ := eval_total a ρ hρ
    obtain ⟨⟨r, hr⟩, _⟩ := apply_total fv (hfs fv hf) av (has av ha)
    refine ⟨⟨r, Eval.app hf ha hr⟩, fun r' h => ?_⟩
    cases h with
    | app h₁ h₂ h₃ => exact (apply_total _ (hfs _ h₁) _ (has _ h₂)).2 _ h₃
  | .fold f a, ρ, hρ => by
    obtain ⟨⟨fv, hf⟩, hfs⟩ := eval_total f ρ hρ
    obtain ⟨⟨av, ha⟩, has⟩ := eval_total a ρ hρ
    obtain ⟨⟨r, hr⟩, _⟩ := fold_total (hfs fv hf) av (has av ha)
    refine ⟨⟨r, Eval.fold hf ha hr⟩, fun r' h => ?_⟩
    cases h with
    | fold h₁ h₂ h₃ => exact (fold_total (hfs _ h₁) _ (has _ h₂)).2 _ h₃
  | .moved k e, ρ, hρ => by
    obtain ⟨⟨v, hv⟩, hvs⟩ := eval_total e ρ hρ
    refine ⟨⟨_, Eval.moved hv⟩, fun r h => ?_⟩
    cases h with
    | moved h₁ => exact isGood_shift k (hvs _ h₁)

/-- Every value is good. -/
theorem all_good : ∀ v : Val δ, IsGood v
  | .nothing => isGood_nothing
  | .leaf d => isGood_leaf d
  | .pair a b => isGood_pair (all_good a) (all_good b)
  | .box a => isGood_box (all_good a)
  | .clo d e ρ =>
    isGood_clo (all_good d) fun p hp => eval_total e (.pair p ρ) (isGood_pair hp (all_good ρ))
  | .cast g t => isGood_cast (all_good g) (all_good t)

/-- Every term, in every environment, has a result: evaluation terminates. -/
theorem terminates (e : Term δ) (ρ : Val δ) : ∃ r, Eval e ρ r :=
  (eval_total e ρ (all_good ρ)).1

/-- A function given to a function whose parameter is data gets nothing, so the call is `!`. In
particular a function cannot be given to itself through a data type. -/
theorem apply_data_to_function {d : δ} {e : Term δ} {ρ f r : Val δ} (hf : f.isFun = true)
    (h : Apply (.clo (.leaf d) e ρ) f r) : r = .nothing := by
  have hfit : fit (Val.leaf d) f = .nothing := fit_shape_ne (by rw [shape_fun hf]; simp [shape])
  cases h with
  | fn _ hrun =>
    have hrun' : Run (Val.clo (.leaf d) e ρ) (fit (.leaf d) f) r := hrun
    rw [hfit] at hrun'
    cases hrun' with
    | clo_none => rfl
    | clo hne _ => exact (hne rfl).elim
    | other h => simp [Val.isFun] at h

/-! ## One result -/

mutual
  /-- A term has one result only: the rules are an evaluator. -/
  theorem Eval.det {e : Term δ} {ρ r r' : Val δ} (h : Eval e ρ r) (h' : Eval e ρ r') : r = r' :=
    match e, ρ, r, r', h, h' with
    | _, _, _, _, .var _ _, .var _ _ => rfl
    | _, _, _, _, .leaf _ _, .leaf _ _ => rfl
    | _, _, _, _, .pair h₁ h₂, .pair h₁' h₂' => by rw [Eval.det h₁ h₁', Eval.det h₂ h₂']
    | _, _, _, _, .fst h, .fst h' => by rw [Eval.det h h']
    | _, _, _, _, .snd h, .snd h' => by rw [Eval.det h h']
    | _, _, _, _, .box h, .box h' => by rw [Eval.det h h']
    | _, _, _, _, .unbox h, .unbox h' => by rw [Eval.det h h']
    | _, _, _, _, .prim h₁ h₂, .prim h₁' h₂' => by rw [Eval.det h₁ h₁', Eval.det h₂ h₂']
    | _, _, _, _, .ascribe h₁ h₂, .ascribe h₁' h₂' => by rw [Eval.det h₁ h₁', Eval.det h₂ h₂']
    | _, _, _, _, .define h₁ h₂, .define h₁' h₂' => by
      have e := Eval.det h₁ h₁'; subst e; exact Eval.det h₂ h₂'
    | _, _, _, _, .lam h, .lam h' => by rw [Eval.det h h']
    | _, _, _, _, .arrow h₁ h₂, .arrow h₁' h₂' => by rw [Eval.det h₁ h₁', Eval.det h₂ h₂']
    | _, _, _, _, .app h₁ h₂ h₃, .app h₁' h₂' h₃' => by
      have e₁ := Eval.det h₁ h₁'; have e₂ := Eval.det h₂ h₂'; subst e₁ e₂
      exact Apply.det h₃ h₃'
    | _, _, _, _, .fold h₁ h₂ h₃, .fold h₁' h₂' h₃' => by
      have e₁ := Eval.det h₁ h₁'; have e₂ := Eval.det h₂ h₂'; subst e₁ e₂
      exact Fold.det h₃ h₃'
    | _, _, _, _, .moved h, .moved h' => by rw [Eval.det h h']
  termination_by structural h
  theorem Apply.det {f a r r' : Val δ} (h : Apply f a r) (h' : Apply f a r') : r = r' :=
    match f, a, r, r', h, h' with
    | _, _, _, _, .fn _ h, .fn _ h' => Run.det h h'
    | _, _, _, _, .fn hf _, .pair _ _ => by simp [Val.isFun] at hf
    | _, _, _, _, .fn hf _, .nothing => by simp [Val.isFun] at hf
    | _, _, _, _, .fn hf _, .leaf => by simp [Val.isFun] at hf
    | _, _, _, _, .fn hf _, .box => by simp [Val.isFun] at hf
    | _, _, _, _, .pair _ _, .fn hf _ => by simp [Val.isFun] at hf
    | _, _, _, _, .nothing, .fn hf _ => by simp [Val.isFun] at hf
    | _, _, _, _, .leaf, .fn hf _ => by simp [Val.isFun] at hf
    | _, _, _, _, .box, .fn hf _ => by simp [Val.isFun] at hf
    | _, _, _, _, .pair h₁ h₂, .pair h₁' h₂' => by rw [Apply.det h₁ h₁', Apply.det h₂ h₂']
    | _, _, _, _, .nothing, .nothing => rfl
    | _, _, _, _, .leaf, .leaf => rfl
    | _, _, _, _, .box, .box => rfl
  termination_by structural h
  theorem Run.det {f p r r' : Val δ} (h : Run f p r) (h' : Run f p r') : r = r' :=
    match f, p, r, r', h, h' with
    | _, _, _, _, .clo_none, .clo_none => rfl
    | _, _, _, _, .clo_none, .clo hne _ => (hne rfl).elim
    | _, _, _, _, .clo hne _, .clo_none => (hne rfl).elim
    | _, _, _, _, .clo _ h, .clo _ h' => Eval.det h h'
    | _, _, _, _, .cast h₁ h₂, .cast h₁' h₂' => by rw [Apply.det h₁ h₁', Run.det h₂ h₂']
    | _, _, _, _, .other _, .other _ => rfl
    | _, _, _, _, .other h, .clo_none => by simp [Val.isFun] at h
    | _, _, _, _, .other h, .clo _ _ => by simp [Val.isFun] at h
    | _, _, _, _, .other h, .cast _ _ => by simp [Val.isFun] at h
    | _, _, _, _, .clo_none, .other h => by simp [Val.isFun] at h
    | _, _, _, _, .clo _ _, .other h => by simp [Val.isFun] at h
    | _, _, _, _, .cast _ _, .other h => by simp [Val.isFun] at h
  termination_by structural h
  theorem Fold.det {f v r r' : Val δ} (h : Fold f v r) (h' : Fold f v r') : r = r' :=
    match f, v, r, r', h, h' with
    | _, _, _, _, .box h₁ h₂, .box h₁' h₂' => by
      have e := Fold.det h₁ h₁'; subst e; exact Apply.det h₂ h₂'
    | _, _, _, _, .box _ _, .other h _ => (h _ rfl).elim
    | _, _, _, _, .other h _, .box _ _ => (h _ rfl).elim
    | _, _, _, _, .pair h₁ h₂, .pair h₁' h₂' => by rw [Fold.det h₁ h₁', Fold.det h₂ h₂']
    | _, _, _, _, .pair _ _, .other _ h => (h _ _ rfl).elim
    | _, _, _, _, .other _ h, .pair _ _ => (h _ _ rfl).elim
    | _, _, _, _, .other _ _, .other _ _ => rfl
  termination_by structural h
end

/-- Every term, in every environment, has exactly one result. -/
theorem one_result (e : Term δ) (ρ : Val δ) : ∃ r, Eval e ρ r ∧ ∀ r', Eval e ρ r' → r' = r := by
  obtain ⟨r, hr⟩ := terminates e ρ
  exact ⟨r, hr, fun r' hr' => Eval.det hr' hr⟩

end Nagelfluh.Run
