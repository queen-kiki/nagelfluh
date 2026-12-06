/-!
# Nagelfluh Reduced Core with Structural `fold`

A minimal set-of-tuples model of the reduced Nagelfluh kernel, extending the core with:
- `unbox` (the elimination form for boxes, factoring out `get`),
- `atomTop` / `atomAt` + Kleene `star` (unifying `Any`, `Univ n`, and `T*`),
- `def_` (`x = v; e`, non-strict in `!`),
- dynamic lambda domains (`lam : Term α → Term α → Term α`),
- structural `fold` (catamorphism over nested boxes).

And proving the core language criteria that every former must satisfy:
1. Semiring & partial-order laws
2. Monotonicity (`Term.mono`)
3. Scott continuity (`Term.cont`) — required for `Term.beta`
4. Beta-reduction (`Term.beta`)
5. Lift commutation (`Lift_fold`, `Term.up_within`, `Term.eval_up`)
6. Soundness of checking-by-lifting (`Term.check`)
7. Catamorphism & F-algebra induction laws for `fold` (`fold_within_alg`)
8. Definability of derived formers (`ascribe`, `Univ`, `Any`) and irreducibility of `def_`
-/

namespace NagelfluhCore

universe u
variable {α : Type u}

/-! ## 1. Semantic Domain: Atoms, Words, Languages -/

inductive Letter (α : Type u) : Type u where
  | lit : α → Nat → Letter α
  | box : List (Letter α) → Letter α
  | arr : List (List (Letter α)) → List (Letter α) → Letter α

abbrev Word (α : Type u) := List (Letter α)
def Lang (α : Type u) := Word α → Prop

@[ext] theorem Lang.ext {a b : Lang α} (h : ∀ w, a w ↔ b w) : a = b :=
  funext fun w => propext (h w)

def zero : Lang α := fun _ => False
def one : Lang α := fun w => w = []
def sum (a b : Lang α) : Lang α := fun w => a w ∨ b w
def tup (a b : Lang α) : Lang α := fun w => ∃ u v, a u ∧ b v ∧ w = u ++ v
def single (w : Word α) : Lang α := fun v => v = w
def atom (a : α) (n : Nat) : Lang α := single [.lit a n]
def within (a b : Lang α) : Prop := ∀ w, a w → b w

/-! ## 2. Semiring and Order Laws -/

theorem within_refl (a : Lang α) : within a a := fun _ h => h

theorem within_trans {a b c : Lang α} (h₁ : within a b) (h₂ : within b c) : within a c :=
  fun w h => h₂ w (h₁ w h)

theorem within_antisymm {a b : Lang α} (h₁ : within a b) (h₂ : within b a) : a = b := by
  ext w; exact ⟨h₁ w, h₂ w⟩

theorem zero_within (a : Lang α) : within zero a := fun _ h => h.elim

theorem tup_within {a b A B : Lang α} (ha : within a A) (hb : within b B) :
    within (tup a b) (tup A B) := by
  rintro w ⟨u, v, hu, hv, rfl⟩
  exact ⟨u, v, ha u hu, hb v hv, rfl⟩

theorem sum_mono {a b A B : Lang α} (ha : within a A) (hb : within b B) :
    within (sum a b) (sum A B) := by
  rintro w (h | h)
  · exact Or.inl (ha w h)
  · exact Or.inr (hb w h)

theorem tup_one (a : Lang α) : tup a one = a := by
  ext w; constructor
  · rintro ⟨u, v, hu, hv, rfl⟩; cases hv; simpa using hu
  · intro h; exact ⟨w, [], h, rfl, by simp⟩

theorem one_tup (a : Lang α) : tup one a = a := by
  ext w; constructor
  · rintro ⟨u, v, hu, hv, rfl⟩; cases hu; simpa using hv
  · intro h; exact ⟨[], w, rfl, h, by simp⟩

theorem tup_assoc (a b c : Lang α) : tup (tup a b) c = tup a (tup b c) := by
  ext w; constructor
  · rintro ⟨_, x, ⟨u, v, hu, hv, rfl⟩, hx, rfl⟩
    exact ⟨u, v ++ x, hu, ⟨v, x, hv, hx, rfl⟩, by simp⟩
  · rintro ⟨u, _, hu, ⟨v, x, hv, hx, rfl⟩, rfl⟩
    exact ⟨u ++ v, x, ⟨u, v, hu, hv, rfl⟩, hx, by simp⟩

theorem tup_zero (a : Lang α) : tup a zero = zero := by
  ext w; constructor
  · rintro ⟨_, _, _, hv, _⟩; exact hv
  · intro h; exact h.elim

theorem zero_tup (a : Lang α) : tup zero a = zero := by
  ext w; constructor
  · rintro ⟨_, _, hu, _, _⟩; exact hu
  · intro h; exact h.elim

/-! ## 3. Levels, Lift, and Typing -/

def Letter.lift : Letter α → Letter α
  | .lit a n => .lit a (n + 1)
  | .box w => .box (w.map Letter.lift)
  | .arr β b => .arr (β.map (fun w => w.map Letter.lift)) (b.map Letter.lift)
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ b›; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ β›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)

def Letter.lower : Letter α → Letter α
  | .lit a n => .lit a (n - 1)
  | .box w => .box (w.map Letter.lower)
  | .arr β b => .arr (β.map (fun w => w.map Letter.lower)) (b.map Letter.lower)
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ b›; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ β›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)

theorem map_lower_lift (w : Word α) (h : ∀ x ∈ w, x.lift.lower = x) :
    (w.map Letter.lift).map Letter.lower = w := by
  rw [List.map_map]
  calc w.map (Letter.lower ∘ Letter.lift) = w.map id :=
        List.map_congr_left (fun x hx => h x hx)
    _ = w := List.map_id w

theorem Letter.lower_lift : ∀ l : Letter α, l.lift.lower = l
  | .lit a n => by simp [Letter.lift, Letter.lower]
  | .box w => by
    have h : ∀ x ∈ w, x.lift.lower = x := fun x _ => Letter.lower_lift x
    simp only [Letter.lift, Letter.lower]
    rw [map_lower_lift w h]
  | .arr β b => by
    have hb : ∀ x ∈ b, x.lift.lower = x := fun x _ => Letter.lower_lift x
    have hβ : ∀ w ∈ β, ∀ x ∈ w, x.lift.lower = x := fun w _ x _ => Letter.lower_lift x
    simp only [Letter.lift, Letter.lower]
    rw [map_lower_lift b hb, List.map_map]
    congr 1
    calc β.map ((fun w => w.map Letter.lower) ∘ (fun w => w.map Letter.lift)) = β.map id :=
          List.map_congr_left (fun w hw => map_lower_lift w (hβ w hw))
      _ = β := List.map_id β
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ b›; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ β›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)

def liftW (w : Word α) : Word α := w.map Letter.lift

theorem liftW_inj {u v : Word α} (h : liftW u = liftW v) : u = v := by
  have h' : (liftW u).map Letter.lower = (liftW v).map Letter.lower := congrArg _ h
  simpa [liftW, map_lower_lift _ (fun x _ => Letter.lower_lift x)] using h'

theorem liftW_nil : liftW ([] : Word α) = [] := rfl
theorem liftW_cons (l : Letter α) (w : Word α) : liftW (l :: w) = l.lift :: liftW w := rfl
theorem liftW_append (u v : Word α) : liftW (u ++ v) = liftW u ++ liftW v := List.map_append ..
theorem liftW_box (w : Word α) : liftW [.box w] = [.box (liftW w)] := by
  simp [liftW, Letter.lift]
theorem liftW_arr (β : List (Word α)) (b : Word α) :
    liftW [.arr β b] = [.arr (β.map liftW) (liftW b)] := by
  simp [liftW, Letter.lift]

def Lift (a : Lang α) : Lang α := fun w => ∃ u, a u ∧ w = liftW u
def ofType (e T : Lang α) : Prop := within (Lift e) T

theorem Lift_liftW {a : Lang α} {u : Word α} : Lift a (liftW u) ↔ a u := by
  constructor
  · rintro ⟨v, hv, h⟩; rw [liftW_inj h]; exact hv
  · intro h; exact ⟨u, h, rfl⟩

theorem Lift_mono {a b : Lang α} (h : within a b) : within (Lift a) (Lift b) := by
  rintro w ⟨u, hu, rfl⟩; exact ⟨u, h u hu, rfl⟩

theorem Lift_zero : Lift (zero : Lang α) = zero := by
  ext w; constructor
  · rintro ⟨_, h, _⟩; exact h
  · intro h; exact h.elim

theorem Lift_one : Lift (one : Lang α) = one := by
  ext w; constructor
  · rintro ⟨u, hu, rfl⟩; cases hu; rfl
  · intro h; cases h; exact ⟨[], rfl, rfl⟩

theorem Lift_sum (a b : Lang α) : Lift (sum a b) = sum (Lift a) (Lift b) := by
  ext w; constructor
  · rintro ⟨u, hu | hu, rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨u, hu, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨u, Or.inl hu, rfl⟩
    · exact ⟨u, Or.inr hu, rfl⟩

theorem Lift_tup (a b : Lang α) : Lift (tup a b) = tup (Lift a) (Lift b) := by
  ext w; constructor
  · rintro ⟨_, ⟨u, v, hu, hv, rfl⟩, rfl⟩
    exact ⟨liftW u, liftW v, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, liftW_append u v⟩
  · rintro ⟨_, _, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u ++ v, ⟨u, v, hu, hv, rfl⟩, (liftW_append u v).symm⟩

/-! ## 4. Boxes, Unbox, and Kleene Star (Unifying `Any`, `Univ`, `T*`) -/

def box (a : Lang α) : Lang α := fun w => ∃ u, a u ∧ w = [.box u]
def unbox (a : Lang α) : Lang α := fun w => a [.box w]

theorem box_mono {a b : Lang α} (h : within a b) : within (box a) (box b) := by
  rintro w ⟨u, hu, rfl⟩; exact ⟨u, h u hu, rfl⟩

theorem unbox_mono {a b : Lang α} (h : within a b) : within (unbox a) (unbox b) :=
  fun w hw => h [.box w] hw

theorem unbox_box (a : Lang α) : unbox (box a) = a := by
  ext w; constructor
  · rintro ⟨u, hu, h⟩; cases h; exact hu
  · intro h; exact ⟨w, h, rfl⟩

theorem Lift_box (a : Lang α) : Lift (box a) = box (Lift a) := by
  ext w; constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨liftW u, ⟨u, hu, rfl⟩, liftW_box u⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨[.box u], ⟨u, hu, rfl⟩, (liftW_box u).symm⟩

theorem Lift_unbox (a : Lang α) : Lift (unbox a) = unbox (Lift a) := by
  ext w; constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨[.box u], hu, (liftW_box u).symm⟩
  · rintro ⟨v, hv, h⟩
    cases v with
    | nil => simp [liftW] at h
    | cons l rest =>
      cases rest with
      | cons _ _ => simp [liftW] at h
      | nil =>
        simp only [liftW, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
        cases l with
        | lit _ _ => simp [Letter.lift] at h
        | arr _ _ => simp [Letter.lift] at h
        | box u =>
          simp [Letter.lift] at h
          exact ⟨u, hv, h⟩

/-- Level predicate on letters. -/
def Letter.isLevel (n : Nat) : Letter α → Bool
  | .lit _ m => m == n
  | .box w => w.all (fun l => l.isLevel n)
  | .arr β b => β.all (fun w => w.all (fun l => l.isLevel n)) && b.all (fun l => l.isLevel n)
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ b›; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ β›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ w›; omega)

/-- Single-atom top (`Atom`), single-atom at level `n` (`Atom@n`), and Kleene star (`T*`). -/
def atomTop : Lang α := fun w => ∃ l, w = [l]
def atomAt (n : Nat) : Lang α := fun w => ∃ l, w = [l] ∧ l.isLevel n = true
def star (T : Lang α) : Lang α := fun w => ∀ l ∈ w, T [l]

/-- `Univ n` and `Any` are both instances of Kleene `star`. -/
def Univ (n : Nat) : Lang α := fun w => ∀ l ∈ w, l.isLevel (n + 1) = true
def everything : Lang α := fun _ => True

theorem star_atomAt_eq_Univ (n : Nat) : star (atomAt (n + 1)) = (Univ n : Lang α) := by
  ext w; constructor
  · intro h l hl; obtain ⟨l', hl', hlev⟩ := h l hl; cases hl'; exact hlev
  · intro h l hl; exact ⟨l, rfl, h l hl⟩

theorem star_atomTop_eq_everything : star (atomTop : Lang α) = everything := by
  ext w; constructor
  · intro _; trivial
  · intro _ l _; exact ⟨l, rfl⟩

/-! ## 5. Continuity and Finite Support -/

def ofList (β : List (Word α)) : Lang α := fun u => u ∈ β

theorem ofList_within {β : List (Word α)} {X : Lang α} :
    within (ofList β) X ↔ ∀ u ∈ β, X u := Iff.rfl

theorem ofList_map_liftW (β : List (Word α)) : ofList (β.map liftW) = Lift (ofList β) := by
  ext w; constructor
  · intro h; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h; exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact List.mem_map_of_mem hu

/-- Scott continuity: every output word is witnessed by a finite subset of the input. -/
def Cont (f : Lang α → Lang α) : Prop :=
  ∀ X w, f X w ↔ ∃ β : List (Word α), within (ofList β) X ∧ f (ofList β) w

theorem Cont.mono {f : Lang α → Lang α} (hf : Cont f) {X Y : Lang α} (h : within X Y) :
    within (f X) (f Y) := by
  intro w hw
  obtain ⟨β, hβ, hfw⟩ := (hf X w).mp hw
  exact (hf Y w).mpr ⟨β, within_trans hβ h, hfw⟩

theorem Cont_id : Cont (fun X : Lang α => X) := by
  intro X w; constructor
  · intro hw; exact ⟨[w], by intro u hu; simp [ofList] at hu; rw [hu]; exact hw, by simp [ofList]⟩
  · rintro ⟨β, hβ, hw⟩; exact hβ w hw

theorem Cont_const (c : Lang α) : Cont (fun _ : Lang α => c) := by
  intro X w; constructor
  · intro hw; exact ⟨[], (fun _ hu => nomatch hu), hw⟩
  · rintro ⟨_, _, hw⟩; exact hw

theorem Cont_sum {f g : Lang α → Lang α} (hf : Cont f) (hg : Cont g) :
    Cont (fun X => sum (f X) (g X)) := by
  intro X w; constructor
  · rintro (h | h)
    · obtain ⟨β, hβ, hfw⟩ := (hf X w).mp h
      exact ⟨β, hβ, Or.inl hfw⟩
    · obtain ⟨β, hβ, hgw⟩ := (hg X w).mp h
      exact ⟨β, hβ, Or.inr hgw⟩
  · rintro ⟨β, hβ, h | h⟩
    · exact Or.inl ((hf X w).mpr ⟨β, hβ, h⟩)
    · exact Or.inr ((hg X w).mpr ⟨β, hβ, h⟩)

theorem Cont_tup {f g : Lang α → Lang α} (hf : Cont f) (hg : Cont g) :
    Cont (fun X => tup (f X) (g X)) := by
  intro X w; constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    obtain ⟨β₁, hβ₁, hfu⟩ := (hf X u).mp hu
    obtain ⟨β₂, hβ₂, hgv⟩ := (hg X v).mp hv
    refine ⟨β₁ ++ β₂, ?_, u, v, ?_, ?_, rfl⟩
    · intro x hx
      cases List.mem_append.mp hx with
      | inl h => exact hβ₁ x h
      | inr h => exact hβ₂ x h
    · exact hf.mono (fun x hx => List.mem_append_left β₂ hx) u hfu
    · exact hg.mono (fun x hx => List.mem_append_right β₁ hx) v hgv
  · rintro ⟨β, hβ, u, v, hfu, hgv, rfl⟩
    exact ⟨u, v, (hf X u).mpr ⟨β, hβ, hfu⟩, (hg X v).mpr ⟨β, hβ, hgv⟩, rfl⟩

/-- A linear operator `L` acts word-by-word and preserves continuity. -/
def Lin (L : Lang α → Lang α) : Prop :=
  ∀ X w, L X w ↔ ∃ u, X u ∧ L (single u) w

theorem Cont_lin {f : Lang α → Lang α} {L : Lang α → Lang α} (hf : Cont f) (hL : Lin L) :
    Cont (fun X => L (f X)) := by
  intro X w; constructor
  · intro hw
    obtain ⟨u, hu, hLu⟩ := (hL (f X) w).mp hw
    obtain ⟨β, hβ, hfu⟩ := (hf X u).mp hu
    exact ⟨β, hβ, (hL (f (ofList β)) w).mpr ⟨u, hfu, hLu⟩⟩
  · rintro ⟨β, hβ, hw⟩
    obtain ⟨u, hu, hLu⟩ := (hL (f (ofList β)) w).mp hw
    exact (hL (f X) w).mpr ⟨u, (hf X u).mpr ⟨β, hβ, hu⟩, hLu⟩

theorem Lin_box : Lin (box : Lang α → Lang α) := by
  intro X w; constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, u, rfl, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩; cases hv; exact ⟨u, hu, rfl⟩

theorem Lin_unbox : Lin (unbox : Lang α → Lang α) := by
  intro X w; constructor
  · intro h; exact ⟨[.box w], h, rfl⟩
  · rintro ⟨u, hu, h⟩; unfold unbox single at h; unfold unbox; rw [h]; exact hu

theorem Lin_Lift : Lin (Lift : Lang α → Lang α) := by
  intro X w; constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, u, rfl, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩; cases hv; exact ⟨u, hu, rfl⟩

/-! ## 6. Functions as Graphs and General Application -/

def graph (D : Lang α) (f : Lang α → Lang α) : Lang α :=
  fun w => ∃ β b, w = [.arr β b] ∧ β ≠ [] ∧ (∀ u ∈ β, D (liftW u)) ∧ f (ofList β) b

def steps : Word α → Option (List (List (Word α) × Word α))
  | [] => some []
  | .arr β b :: w => (steps w).map (fun rest => (β, b) :: rest)
  | _ :: _ => none

def prodList : List (List (Word α)) → List (Word α)
  | [] => [[]]
  | β :: rest => β.flatMap fun u => (prodList rest).map fun v => u ++ v

def Apply (F X : Lang α) : Lang α :=
  fun r => ∃ w s, F w ∧ steps w = some s ∧
    (∀ u ∈ prodList (s.map Prod.fst), X u) ∧ r = (s.map Prod.snd).flatten

theorem steps_liftW : ∀ w : Word α,
    steps (liftW w) = (steps w).map (fun s => s.map (fun p => (p.1.map liftW, liftW p.2)))
  | [] => rfl
  | .lit _ _ :: _ => by simp [liftW, Letter.lift, steps]
  | .box _ :: _ => by simp [liftW, Letter.lift, steps]
  | .arr β b :: w => by
    simp only [liftW_cons, Letter.lift, steps, steps_liftW w]
    cases steps w <;> rfl

theorem prodList_map_liftW : ∀ B : List (List (Word α)),
    prodList (B.map (fun β => β.map liftW)) = (prodList B).map liftW
  | [] => rfl
  | β :: B => by
    simp only [List.map_cons, prodList, prodList_map_liftW B, List.flatMap_map, List.map_flatMap]
    congr 1; funext u
    simp only [List.map_map]
    congr 1; funext v
    exact (liftW_append u v).symm

theorem flatten_map_liftW : ∀ bs : List (Word α),
    (bs.map liftW).flatten = liftW bs.flatten
  | [] => rfl
  | b :: bs => by simp [flatten_map_liftW bs, liftW_append]

theorem Apply_mono {F F' X X' : Lang α} (hF : within F F') (hX : within X X') :
    within (Apply F X) (Apply F' X') := by
  rintro r ⟨w, s, hw, hs, hprod, hr⟩
  exact ⟨w, s, hF w hw, hs, fun u hu => hX u (hprod u hu), hr⟩

theorem Lift_Apply (F X : Lang α) : Lift (Apply F X) = Apply (Lift F) (Lift X) := by
  ext r; constructor
  · rintro ⟨_, ⟨w, s, hw, hs, hprod, rfl⟩, rfl⟩
    refine ⟨liftW w, s.map (fun p => (p.1.map liftW, liftW p.2)), ⟨w, hw, rfl⟩, ?_, ?_, ?_⟩
    · rw [steps_liftW, hs]; rfl
    · intro u hu
      have hmap : (s.map (fun p => (p.1.map liftW, liftW p.2))).map Prod.fst
          = (s.map Prod.fst).map (fun β => β.map liftW) := by
        simp [List.map_map]
      rw [hmap, prodList_map_liftW] at hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact ⟨v, hprod v hv, rfl⟩
    · have hmap : (s.map (fun p => (p.1.map liftW, liftW p.2))).map Prod.snd
          = (s.map Prod.snd).map liftW := by
        simp [List.map_map]
      rw [hmap, flatten_map_liftW]
  · rintro ⟨_, s', ⟨w, hw, rfl⟩, hs', hprod, rfl⟩
    rw [steps_liftW] at hs'
    cases hs : steps w with
    | none => rw [hs] at hs'; cases hs'
    | some s =>
      rw [hs] at hs'
      simp only [Option.map_some, Option.some.injEq] at hs'
      subst hs'
      refine ⟨(s.map Prod.snd).flatten, ⟨w, s, hw, hs, ?_, rfl⟩, ?_⟩
      · intro v hv
        have hmap : (s.map (fun p => (p.1.map liftW, liftW p.2))).map Prod.fst
            = (s.map Prod.fst).map (fun β => β.map liftW) := by
          simp [List.map_map]
        have hmem : liftW v ∈ prodList ((s.map (fun p => (p.1.map liftW, liftW p.2))).map Prod.fst) := by
          rw [hmap, prodList_map_liftW]; exact List.mem_map_of_mem hv
        exact Lift_liftW.mp (hprod _ hmem)
      · have hmap : (s.map (fun p => (p.1.map liftW, liftW p.2))).map Prod.snd
            = (s.map Prod.snd).map liftW := by
          simp [List.map_map]
        rw [hmap, flatten_map_liftW]

theorem graph_mono {D D' : Lang α} {f f' : Lang α → Lang α}
    (hD : within D D') (hf : ∀ X, within (f X) (f' X)) :
    within (graph D f) (graph D' f') := by
  rintro w ⟨β, b, rfl, hne, hβ, hb⟩
  exact ⟨β, b, rfl, hne, fun u hu => hD _ (hβ u hu), hf (ofList β) b hb⟩

theorem Cont_apply {f g : Lang α → Lang α} (hf : Cont f) (hg : Cont g) :
    Cont (fun X => Apply (f X) (g X)) := by
  intro X r; constructor
  · rintro ⟨w, s, hw, hs, hprod, rfl⟩
    obtain ⟨βf, hβf, hfw⟩ := (hf X w).mp hw
    have hfin : ∀ L : List (Word α), (∀ u ∈ L, g X u) →
        ∃ γ : List (Word α), within (ofList γ) X ∧ ∀ u ∈ L, g (ofList γ) u := by
      intro L
      induction L with
      | nil => intro _; exact ⟨[], (fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
      | cons u rest ih =>
        intro hL
        obtain ⟨γ₁, hγ₁, hgu⟩ := (hg X u).mp (hL u (by simp))
        obtain ⟨γ₂, hγ₂, hgrest⟩ := ih (fun v hv => hL v (by simp [hv]))
        refine ⟨γ₁ ++ γ₂, ?_, ?_⟩
        · intro x hx
          cases List.mem_append.mp hx with
          | inl h => exact hγ₁ x h
          | inr h => exact hγ₂ x h
        · intro v hv
          simp only [List.mem_cons] at hv
          cases hv with
          | inl h => rw [h]; exact hg.mono (fun x hx => List.mem_append_left γ₂ hx) u hgu
          | inr h => exact hg.mono (fun x hx => List.mem_append_right γ₁ hx) v (hgrest v h)
    obtain ⟨γ, hγ, hgprod⟩ := hfin _ hprod
    refine ⟨βf ++ γ, ?_, w, s, ?_, hs, ?_, rfl⟩
    · intro x hx
      cases List.mem_append.mp hx with
      | inl h => exact hβf x h
      | inr h => exact hγ x h
    · exact hf.mono (fun x hx => List.mem_append_left γ hx) w hfw
    · intro u hu; exact hg.mono (fun x hx => List.mem_append_right βf hx) u (hgprod u hu)
  · rintro ⟨β, hβ, w, s, hfw, hs, hprod, rfl⟩
    exact ⟨w, s, (hf X w).mpr ⟨β, hβ, hfw⟩, hs, fun u hu => (hg X u).mpr ⟨β, hβ, hprod u hu⟩, rfl⟩

/-- Continuity of dynamic `lam`: continuous in BOTH the domain `D` and the body `Φ`. -/
theorem Cont_graph_dyn {D : Lang α → Lang α} {Φ : Lang α → Lang α → Lang α}
    (hD : Cont D) (hΦ : ∀ Y, Cont (fun X => Φ X Y)) :
    Cont (fun X => graph (D X) (Φ X)) := by
  intro X w; constructor
  · rintro ⟨β, b, rfl, hne, hβ, hb⟩
    have hfinD : ∀ L : List (Word α), (∀ u ∈ L, D X (liftW u)) →
        ∃ γ : List (Word α), within (ofList γ) X ∧ ∀ u ∈ L, D (ofList γ) (liftW u) := by
      intro L
      induction L with
      | nil => intro _; exact ⟨[], (fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
      | cons u rest ih =>
        intro hL
        obtain ⟨γ₁, hγ₁, hDu⟩ := (hD X (liftW u)).mp (hL u (by simp))
        obtain ⟨γ₂, hγ₂, hDrest⟩ := ih (fun v hv => hL v (by simp [hv]))
        refine ⟨γ₁ ++ γ₂, ?_, ?_⟩
        · intro x hx
          cases List.mem_append.mp hx with
          | inl h => exact hγ₁ x h
          | inr h => exact hγ₂ x h
        · intro v hv
          simp only [List.mem_cons] at hv
          cases hv with
          | inl h => rw [h]; exact hD.mono (fun x hx => List.mem_append_left γ₂ hx) _ hDu
          | inr h => exact hD.mono (fun x hx => List.mem_append_right γ₁ hx) _ (hDrest v h)
    obtain ⟨γ₁, hγ₁, hDβ⟩ := hfinD β hβ
    obtain ⟨γ₂, hγ₂, hΦb⟩ := (hΦ (ofList β) X b).mp hb
    refine ⟨γ₁ ++ γ₂, ?_, β, b, rfl, hne, ?_, ?_⟩
    · intro x hx
      cases List.mem_append.mp hx with
      | inl h => exact hγ₁ x h
      | inr h => exact hγ₂ x h
    · intro u hu; exact hD.mono (fun x hx => List.mem_append_left γ₂ hx) _ (hDβ u hu)
    · exact (hΦ (ofList β)).mono (fun x hx => List.mem_append_right γ₁ hx) b hΦb
  · rintro ⟨γ, hγ, β, b, rfl, hne, hβ, hb⟩
    refine ⟨β, b, rfl, hne, ?_, ?_⟩
    · intro u hu; exact (hD X (liftW u)).mpr ⟨γ, hγ, hβ u hu⟩
    · exact (hΦ (ofList β) X b).mpr ⟨γ, hγ, hb⟩

/-- Beta-reduction for `Apply (graph D f) X`, powered by `Cont f`. -/
theorem Apply_graph {f : Lang α → Lang α} (hf : Cont f) (D X : Lang α) :
    Apply (graph D f) X =
      fun b => (∃ u, X u ∧ D (liftW u)) ∧ f (fun u => X u ∧ D (liftW u)) b := by
  ext b; constructor
  · rintro ⟨w, s, ⟨β, b', rfl, hne, hβ, hb'⟩, hs, hprod, rfl⟩
    simp [steps] at hs; subst hs
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hβX : ∀ u ∈ β, X u := by
      intro u hu
      apply hprod
      simp only [prodList, List.map_cons, List.map_nil, List.mem_flatMap]
      exact ⟨u, hu, by simp⟩
    have hne' : ∃ u, X u ∧ D (liftW u) := by
      cases β with
      | nil => exact (hne rfl).elim
      | cons u _ => exact ⟨u, hβX u (by simp), hβ u (by simp)⟩
    refine ⟨hne', (hf _ b').mpr ⟨β, fun u hu => ⟨hβX u hu, hβ u hu⟩, hb'⟩⟩
  · rintro ⟨⟨u₀, hu₀, hDu₀⟩, hfb⟩
    obtain ⟨β, hβ, hfb'⟩ := (hf _ b).mp hfb
    let β' := u₀ :: β
    have hβ' : within (ofList β') (fun u => X u ∧ D (liftW u)) := by
      intro u hu
      simp only [ofList, β', List.mem_cons] at hu
      cases hu with
      | inl h => rw [h]; exact ⟨hu₀, hDu₀⟩
      | inr h => exact hβ u h
    have hfb'' : f (ofList β') b := hf.mono (fun u hu => List.mem_cons_of_mem u₀ hu) b hfb'
    refine ⟨[.arr β' b], [(β', b)], ⟨β', b, rfl, List.cons_ne_nil u₀ β, fun u hu => (hβ' u hu).2, hfb''⟩,
      rfl, ?_, by simp⟩
    intro u hu
    simp only [List.map_cons, List.map_nil, prodList, List.mem_flatMap] at hu
    obtain ⟨v, hv, hu'⟩ := hu
    simp only [List.append_nil, List.mem_singleton] at hu'
    subst hu'
    exact (hβ' u hv).1

/-! ## 7. Structural `fold` (Catamorphism over Nested Boxes) -/

mutual
  /-- Fold one letter bottom-up: leaves stay as themselves; a box folds its contents and applies `F`. -/
  def foldL (F : Lang α) : Letter α → Lang α
    | .lit a n => single [.lit a n]
    | .arr β b => single [.arr β b]
    | .box w => Apply F (foldW F w)

  /-- Fold a flat word by concatenating the folded letters. -/
  def foldW (F : Lang α) : Word α → Lang α
    | [] => one
    | l :: w => tup (foldL F l) (foldW F w)
end

/-- Structural `fold F X`: folds every alternative of `X` bottom-up through nested boxes. -/
def fold (F X : Lang α) : Lang α := fun r => ∃ w, X w ∧ foldW F w r

theorem foldW_append (F : Lang α) : ∀ u v : Word α,
    foldW F (u ++ v) = tup (foldW F u) (foldW F v)
  | [], v => by simp [foldW, one_tup]
  | l :: u, v => by simp [foldW, foldW_append F u v, tup_assoc]

/-! ### 7.1 Algebraic / Catamorphism Equations of `fold` -/

theorem fold_zero (F : Lang α) : fold F zero = zero := by
  ext r; constructor
  · rintro ⟨_, h, _⟩; exact h
  · intro h; exact h.elim

theorem fold_one (F : Lang α) : fold F one = one := by
  ext r; constructor
  · rintro ⟨w, hw, hr⟩; cases hw; exact hr
  · intro h; exact ⟨[], rfl, h⟩

theorem fold_sum (F a b : Lang α) : fold F (sum a b) = sum (fold F a) (fold F b) := by
  ext r; constructor
  · rintro ⟨w, hw | hw, hr⟩
    · exact Or.inl ⟨w, hw, hr⟩
    · exact Or.inr ⟨w, hw, hr⟩
  · rintro (⟨w, hw, hr⟩ | ⟨w, hw, hr⟩)
    · exact ⟨w, Or.inl hw, hr⟩
    · exact ⟨w, Or.inr hw, hr⟩

theorem fold_tup (F a b : Lang α) : fold F (tup a b) = tup (fold F a) (fold F b) := by
  ext r; constructor
  · rintro ⟨_, ⟨u, v, hu, hv, rfl⟩, hr⟩
    rw [foldW_append] at hr
    obtain ⟨r₁, r₂, hr₁, hr₂, rfl⟩ := hr
    exact ⟨r₁, r₂, ⟨u, hu, hr₁⟩, ⟨v, hv, hr₂⟩, rfl⟩
  · rintro ⟨r₁, r₂, ⟨u, hu, hr₁⟩, ⟨v, hv, hr₂⟩, rfl⟩
    refine ⟨u ++ v, ⟨u, v, hu, hv, rfl⟩, ?_⟩
    rw [foldW_append]
    exact ⟨r₁, r₂, hr₁, hr₂, rfl⟩

theorem fold_atom (F : Lang α) (a : α) (n : Nat) : fold F (atom a n) = atom a n := by
  ext r; constructor
  · rintro ⟨w, hw, hr⟩
    cases hw
    simp [foldW, foldL, tup_one] at hr
    exact hr
  · intro h
    refine ⟨[.lit a n], rfl, ?_⟩
    simp [foldW, foldL, tup_one]
    exact h

theorem fold_box_single (F : Lang α) (w : Word α) :
    fold F (box (single w)) = Apply F (foldW F w) := by
  ext r; constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hr⟩
    cases hu
    simp [foldW, foldL, tup_one] at hr
    exact hr
  · intro hr
    refine ⟨[.box w], ⟨w, rfl, rfl⟩, ?_⟩
    simp [foldW, foldL, tup_one]
    exact hr

/-! ### 7.2 Monotonicity, Continuity, and Lift Commutation of `fold` -/

mutual
  theorem foldL_mono {F F' : Lang α} (hF : within F F') : ∀ l : Letter α,
      within (foldL F l) (foldL F' l)
    | .lit _ _ => within_refl _
    | .arr _ _ => within_refl _
    | .box w => Apply_mono hF (foldW_mono hF w)

  theorem foldW_mono {F F' : Lang α} (hF : within F F') : ∀ w : Word α,
      within (foldW F w) (foldW F' w)
    | [] => within_refl _
    | l :: w => tup_within (foldL_mono hF l) (foldW_mono hF w)
end

theorem fold_mono {F F' X X' : Lang α} (hF : within F F') (hX : within X X') :
    within (fold F X) (fold F' X') := by
  rintro r ⟨w, hw, hr⟩
  exact ⟨w, hX w hw, foldW_mono hF w r hr⟩

mutual
  theorem Cont_foldL {f : Lang α → Lang α} (hf : Cont f) : ∀ l : Letter α,
      Cont (fun X => foldL (f X) l)
    | .lit _ _ => Cont_const _
    | .arr _ _ => Cont_const _
    | .box w => Cont_apply hf (Cont_foldW hf w)

  theorem Cont_foldW {f : Lang α → Lang α} (hf : Cont f) : ∀ w : Word α,
      Cont (fun X => foldW (f X) w)
    | [] => Cont_const _
    | l :: w => Cont_tup (Cont_foldL hf l) (Cont_foldW hf w)
end

theorem Cont_fold {f g : Lang α → Lang α} (hf : Cont f) (hg : Cont g) :
    Cont (fun X => fold (f X) (g X)) := by
  intro X r; constructor
  · rintro ⟨w, hw, hr⟩
    obtain ⟨β₁, hβ₁, hgw⟩ := (hg X w).mp hw
    obtain ⟨β₂, hβ₂, hfr⟩ := (Cont_foldW hf w X r).mp hr
    refine ⟨β₁ ++ β₂, ?_, w, ?_, ?_⟩
    · intro x hx
      cases List.mem_append.mp hx with
      | inl h => exact hβ₁ x h
      | inr h => exact hβ₂ x h
    · exact hg.mono (fun x hx => List.mem_append_left β₂ hx) w hgw
    · exact (Cont_foldW hf w).mono (fun x hx => List.mem_append_right β₁ hx) r hfr
  · rintro ⟨β, hβ, w, hgw, hfr⟩
    exact ⟨w, (hg X w).mpr ⟨β, hβ, hgw⟩, (Cont_foldW hf w X r).mpr ⟨β, hβ, hfr⟩⟩

mutual
  theorem Lift_foldL (F : Lang α) : ∀ l : Letter α,
      Lift (foldL F l) = foldL (Lift F) l.lift
    | .lit a n => by
      ext r; simp [Lift, foldL, single, liftW, Letter.lift]
    | .arr β b => by
      ext r; simp [Lift, foldL, single, liftW, Letter.lift]
    | .box w => by
      simp only [foldL, Letter.lift, Lift_Apply, Lift_foldW F w]; rfl

  theorem Lift_foldW (F : Lang α) : ∀ w : Word α,
      Lift (foldW F w) = foldW (Lift F) (liftW w)
    | [] => Lift_one
    | l :: w => by
      simp only [foldW, liftW_cons, Lift_tup, Lift_foldL F l, Lift_foldW F w]
end

theorem Lift_fold (F X : Lang α) : Lift (fold F X) = fold (Lift F) (Lift X) := by
  ext r; constructor
  · rintro ⟨_, ⟨w, hw, hr⟩, rfl⟩
    exact ⟨liftW w, ⟨w, hw, rfl⟩, by rw [← Lift_foldW F w]; exact ⟨_, hr, rfl⟩⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, hr⟩
    rw [← Lift_foldW F w] at hr
    obtain ⟨r₀, hr₀, rfl⟩ := hr
    exact ⟨r₀, ⟨w, hw, hr₀⟩, rfl⟩

/-! ### 7.3 F-Algebra Induction / Soundness for `fold` -/

/-- A carrier `T` is a closed `F`-algebra if it holds `()`, is closed under `,`,
holds leaves (or whatever leaves appear), and is closed under `Apply F`. -/
structure FoldAlg (F T : Lang α) : Prop where
  one_mem : within one T
  tup_closed : ∀ a b, within a T → within b T → within (tup a b) T
  step_closed : within (Apply F T) T

mutual
  theorem foldL_within_alg {F T : Lang α} (hAlg : FoldAlg F T)
      (hLeaves : ∀ l : Letter α, (∀ w, l ≠ .box w) → T [l]) :
      ∀ l : Letter α, within (foldL F l) T
    | .lit a n => by
      intro w hw; cases hw; exact hLeaves (.lit a n) (fun _ h => by cases h)
    | .arr β b => by
      intro w hw; cases hw; exact hLeaves (.arr β b) (fun _ h => by cases h)
    | .box w =>
      within_trans (Apply_mono (within_refl F) (foldW_within_alg hAlg hLeaves w)) hAlg.step_closed

  theorem foldW_within_alg {F T : Lang α} (hAlg : FoldAlg F T)
      (hLeaves : ∀ l : Letter α, (∀ w, l ≠ .box w) → T [l]) :
      ∀ w : Word α, within (foldW F w) T
    | [] => hAlg.one_mem
    | l :: w =>
      hAlg.tup_closed _ _ (foldL_within_alg hAlg hLeaves l) (foldW_within_alg hAlg hLeaves w)
end

/-- Catamorphism soundness: folding any `X` with an `F`-algebra `T` lands inside `T`. -/
theorem fold_within_alg {F T : Lang α} (hAlg : FoldAlg F T)
    (hLeaves : ∀ l : Letter α, (∀ w, l ≠ .box w) → T [l]) (X : Lang α) :
    within (fold F X) T := by
  rintro r ⟨w, _, hr⟩
  exact foldW_within_alg hAlg hLeaves w r hr

/-! ## 8. The Reduced Core Language (`Term`) -/

inductive Term (α : Type u) : Type u where
  | var : Nat → Term α
  | const : Lang α → Term α
  | tup : Term α → Term α → Term α
  | sum : Term α → Term α → Term α
  | box : Term α → Term α
  | unbox : Term α → Term α
  | lift : Term α → Term α
  | def_ : Term α → Term α → Term α
  | lam : Term α → Term α → Term α
  | app : Term α → Term α → Term α
  | fold : Term α → Term α → Term α

abbrev Env (α : Type u) := Nat → Lang α

def Env.cons (X : Lang α) (ρ : Env α) : Env α
  | 0 => X
  | n + 1 => ρ n

def Env.set (ρ : Env α) (i : Nat) (X : Lang α) : Env α := fun j => if j = i then X else ρ j
def Env.up (ρ : Env α) : Env α := fun j => Lift (ρ j)

theorem Env.cons_set (Y X : Lang α) (ρ : Env α) (i : Nat) :
    Env.cons Y (ρ.set i X) = (Env.cons Y ρ).set (i + 1) X := by
  funext j; cases j <;> simp [Env.cons, Env.set]

theorem Env.cons_eq_set (X : Lang α) (ρ : Env α) :
    Env.cons X ρ = (Env.cons zero ρ).set 0 X := by
  funext j; cases j <;> simp [Env.cons, Env.set]

theorem Env.up_cons (X : Lang α) (ρ : Env α) :
    Env.up (Env.cons X ρ) = Env.cons (Lift X) (Env.up ρ) := by
  funext j; cases j <;> rfl

def Term.eval : Term α → Env α → Lang α
  | .var i, ρ => ρ i
  | .const c, _ => c
  | .tup a b, ρ => NagelfluhCore.tup (a.eval ρ) (b.eval ρ)
  | .sum a b, ρ => NagelfluhCore.sum (a.eval ρ) (b.eval ρ)
  | .box a, ρ => NagelfluhCore.box (a.eval ρ)
  | .unbox a, ρ => NagelfluhCore.unbox (a.eval ρ)
  | .lift a, ρ => Lift (a.eval ρ)
  | .def_ v e, ρ => e.eval (Env.cons (v.eval ρ) ρ)
  | .lam D e, ρ => graph (D.eval ρ) (fun X => e.eval (Env.cons X ρ))
  | .app f a, ρ => Apply (f.eval ρ) (a.eval ρ)
  | .fold f a, ρ => NagelfluhCore.fold (f.eval ρ) (a.eval ρ)

/-! ### Criterion 1: Monotonicity -/

theorem Term.mono : ∀ (e : Term α) {ρ ρ' : Env α}, (∀ j, within (ρ j) (ρ' j)) →
    within (e.eval ρ) (e.eval ρ')
  | .var j, _, _, h => h j
  | .const _, _, _, _ => within_refl _
  | .tup a b, _, _, h => tup_within (a.mono h) (b.mono h)
  | .sum a b, _, _, h => sum_mono (a.mono h) (b.mono h)
  | .box a, _, _, h => box_mono (a.mono h)
  | .unbox a, _, _, h => unbox_mono (a.mono h)
  | .lift a, _, _, h => Lift_mono (a.mono h)
  | .def_ v e, _, _, h => e.mono fun j => by
      cases j with
      | zero => exact v.mono h
      | succ j => exact h j
  | .lam D e, _, _, h => graph_mono (D.mono h) fun _ => e.mono fun j => by
      cases j with
      | zero => exact within_refl _
      | succ j => exact h j
  | .app f a, _, _, h => Apply_mono (f.mono h) (a.mono h)
  | .fold f a, _, _, h => fold_mono (f.mono h) (a.mono h)

/-! ### Criterion 2: Scott Continuity -/

theorem Cont_comp {F : Lang α → Lang α → Lang α} {g : Lang α → Lang α}
    (hF1 : ∀ Y, Cont (fun X => F X Y)) (hF2 : ∀ X, Cont (fun Y => F X Y)) (hg : Cont g) :
    Cont (fun X => F X (g X)) := by
  intro X w; constructor
  · intro hw
    obtain ⟨γ, hγ, hFγ⟩ := (hF2 X (g X) w).mp hw
    have hfin : ∀ L : List (Word α), (∀ u ∈ L, g X u) →
        ∃ β : List (Word α), within (ofList β) X ∧ ∀ u ∈ L, g (ofList β) u := by
      intro L
      induction L with
      | nil => intro _; exact ⟨[], (fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
      | cons u rest ih =>
        intro hL
        obtain ⟨β₁, hβ₁, hgu⟩ := (hg X u).mp (hL u (by simp))
        obtain ⟨β₂, hβ₂, hgrest⟩ := ih (fun v hv => hL v (by simp [hv]))
        refine ⟨β₁ ++ β₂, ?_, ?_⟩
        · intro x hx
          cases List.mem_append.mp hx with
          | inl h => exact hβ₁ x h
          | inr h => exact hβ₂ x h
        · intro v hv
          simp only [List.mem_cons] at hv
          cases hv with
          | inl h => rw [h]; exact hg.mono (fun x hx => List.mem_append_left β₂ hx) u hgu
          | inr h => exact hg.mono (fun x hx => List.mem_append_right β₁ hx) v (hgrest v h)
    obtain ⟨β₁, hβ₁, hgγ⟩ := hfin γ hγ
    obtain ⟨β₂, hβ₂, hFβ₂⟩ := (hF1 (ofList γ) X w).mp hFγ
    refine ⟨β₁ ++ β₂, ?_, ?_⟩
    · intro x hx
      cases List.mem_append.mp hx with
      | inl h => exact hβ₁ x h
      | inr h => exact hβ₂ x h
    · have h1 : F (ofList (β₁ ++ β₂)) (ofList γ) w :=
        (hF1 (ofList γ)).mono (fun x hx => List.mem_append_right β₁ hx) w hFβ₂
      have h2 : within (ofList γ) (g (ofList (β₁ ++ β₂))) :=
        fun u hu => hg.mono (fun x hx => List.mem_append_left β₂ hx) u (hgγ u hu)
      exact (hF2 (ofList (β₁ ++ β₂))).mono h2 w h1
  · rintro ⟨β, hβ, hw⟩
    have h1 : F X (g (ofList β)) w := (hF1 (g (ofList β))).mono hβ w hw
    exact (hF2 X).mono (hg.mono hβ) w h1

theorem Term.cont : ∀ (e : Term α) (ρ : Env α) (i : Nat), Cont (fun X => e.eval (ρ.set i X))
  | .var j, ρ, i => by
    by_cases h : j = i
    · have : (fun X : Lang α => (Term.var j).eval (ρ.set i X)) = fun X => X := by
        funext X; simp [Term.eval, Env.set, h]
      rw [this]; exact Cont_id
    · have : (fun X : Lang α => (Term.var j).eval (ρ.set i X)) = fun _ => ρ j := by
        funext X; simp [Term.eval, Env.set, h]
      rw [this]; exact Cont_const _
  | .const c, _, _ => Cont_const c
  | .tup a b, ρ, i => Cont_tup (a.cont ρ i) (b.cont ρ i)
  | .sum a b, ρ, i => Cont_sum (a.cont ρ i) (b.cont ρ i)
  | .box a, ρ, i => Cont_lin (a.cont ρ i) Lin_box
  | .unbox a, ρ, i => Cont_lin (a.cont ρ i) Lin_unbox
  | .lift a, ρ, i => Cont_lin (a.cont ρ i) Lin_Lift
  | .def_ v e, ρ, i => by
    have hF1 : ∀ Y, Cont (fun X => e.eval (Env.cons Y (ρ.set i X))) := fun Y => by
      have : (fun X => e.eval (Env.cons Y (ρ.set i X)))
          = fun X => e.eval ((Env.cons Y ρ).set (i + 1) X) := by
        funext X; rw [Env.cons_set]
      rw [this]; exact e.cont (Env.cons Y ρ) (i + 1)
    have hF2 : ∀ X, Cont (fun Y => e.eval (Env.cons Y (ρ.set i X))) := fun X => by
      have : (fun Y => e.eval (Env.cons Y (ρ.set i X)))
          = fun Y => e.eval ((Env.cons zero (ρ.set i X)).set 0 Y) := by
        funext Y; rw [Env.cons_eq_set]
      rw [this]; exact e.cont _ 0
    exact Cont_comp (F := fun X Y => e.eval (Env.cons Y (ρ.set i X))) hF1 hF2 (v.cont ρ i)
  | .lam D e, ρ, i => by
    have hΦ : ∀ Y, Cont (fun X => e.eval (Env.cons Y (ρ.set i X))) := fun Y => by
      have : (fun X => e.eval (Env.cons Y (ρ.set i X)))
          = fun X => e.eval ((Env.cons Y ρ).set (i + 1) X) := by
        funext X; rw [Env.cons_set]
      rw [this]; exact e.cont (Env.cons Y ρ) (i + 1)
    exact Cont_graph_dyn (D.cont ρ i) hΦ
  | .app f a, ρ, i => Cont_apply (f.cont ρ i) (a.cont ρ i)
  | .fold f a, ρ, i => Cont_fold (f.cont ρ i) (a.cont ρ i)

theorem Term.cont_body (e : Term α) (ρ : Env α) : Cont (fun X => e.eval (Env.cons X ρ)) := by
  have : (fun X => e.eval (Env.cons X ρ)) = fun X => e.eval ((Env.cons zero ρ).set 0 X) := by
    funext X; rw [Env.cons_eq_set]
  rw [this]; exact e.cont _ 0

/-! ### Criterion 3: Beta-Reduction -/

theorem Term.beta (D e a : Term α) (ρ : Env α) :
    (Term.app (.lam D e) a).eval ρ
      = fun b => (∃ u, a.eval ρ u ∧ D.eval ρ (liftW u)) ∧
          e.eval (Env.cons (fun u => a.eval ρ u ∧ D.eval ρ (liftW u)) ρ) b :=
  Apply_graph (e.cont_body ρ) (D.eval ρ) (a.eval ρ)

/-! ### Criterion 4 & 5: Stratification (`up`) and Checking Soundness (`Term.check`) -/

def Term.up : Term α → Term α
  | .var i => .var i
  | .const c => .const (Lift c)
  | .tup a b => .tup a.up b.up
  | .sum a b => .sum a.up b.up
  | .box a => .box a.up
  | .unbox a => .unbox a.up
  | .lift a => .lift a.up
  | .def_ v e => .def_ v.up e.up
  | .lam D e => .lam D.up e.up
  | .app f a => .app f.up a.up
  | .fold f a => .fold f.up a.up

theorem Lift_graph_within {D D' : Lang α} {φ φ' : Lang α → Lang α}
    (hD : within (Lift D) D') (hφ : ∀ X, within (Lift (φ X)) (φ' (Lift X))) :
    within (Lift (graph D φ)) (graph D' φ') := by
  rintro _ ⟨_, ⟨β, b, rfl, hne, hβ, hb⟩, rfl⟩
  rw [liftW_arr]
  refine ⟨β.map liftW, liftW b, rfl, by simpa using hne, ?_, ?_⟩
  · intro u' hu'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
    exact hD _ ⟨liftW u, hβ u hu, rfl⟩
  · rw [ofList_map_liftW]; exact hφ _ _ ⟨b, hb, rfl⟩

theorem Term.up_within : ∀ (e : Term α) (ρ : Env α),
    within (Lift (e.eval ρ)) (e.up.eval (Env.up ρ))
  | .var _, _ => within_refl _
  | .const _, _ => within_refl _
  | .tup a b, ρ => by
    show within (Lift (NagelfluhCore.tup (a.eval ρ) (b.eval ρ)))
      (NagelfluhCore.tup (a.up.eval (Env.up ρ)) (b.up.eval (Env.up ρ)))
    rw [Lift_tup]; exact tup_within (a.up_within ρ) (b.up_within ρ)
  | .sum a b, ρ => by
    show within (Lift (NagelfluhCore.sum (a.eval ρ) (b.eval ρ)))
      (NagelfluhCore.sum (a.up.eval (Env.up ρ)) (b.up.eval (Env.up ρ)))
    rw [Lift_sum]; exact sum_mono (a.up_within ρ) (b.up_within ρ)
  | .box a, ρ => by
    show within (Lift (NagelfluhCore.box (a.eval ρ))) (NagelfluhCore.box (a.up.eval (Env.up ρ)))
    rw [Lift_box]; exact box_mono (a.up_within ρ)
  | .unbox a, ρ => by
    show within (Lift (NagelfluhCore.unbox (a.eval ρ))) (NagelfluhCore.unbox (a.up.eval (Env.up ρ)))
    rw [Lift_unbox]; exact unbox_mono (a.up_within ρ)
  | .lift a, ρ => Lift_mono (a.up_within ρ)
  | .def_ v e, ρ => by
    show within (Lift (e.eval (Env.cons (v.eval ρ) ρ)))
      (e.up.eval (Env.cons (v.up.eval (Env.up ρ)) (Env.up ρ)))
    refine within_trans (e.up_within (Env.cons (v.eval ρ) ρ)) ?_
    rw [Env.up_cons]
    exact e.up.mono fun j => by
      cases j with
      | zero => exact v.up_within ρ
      | succ j => exact within_refl _
  | .lam D e, ρ => by
    show within (Lift (graph (D.eval ρ) fun X => e.eval (Env.cons X ρ)))
      (graph (D.up.eval (Env.up ρ)) fun X => e.up.eval (Env.cons X (Env.up ρ)))
    exact Lift_graph_within (D.up_within ρ) fun X => by rw [← Env.up_cons]; exact e.up_within _
  | .app f a, ρ => by
    show within (Lift (Apply (f.eval ρ) (a.eval ρ)))
      (Apply (f.up.eval (Env.up ρ)) (a.up.eval (Env.up ρ)))
    rw [Lift_Apply]; exact Apply_mono (f.up_within ρ) (a.up_within ρ)
  | .fold f a, ρ => by
    show within (Lift (NagelfluhCore.fold (f.eval ρ) (a.eval ρ)))
      (NagelfluhCore.fold (f.up.eval (Env.up ρ)) (a.up.eval (Env.up ρ)))
    rw [Lift_fold]; exact fold_mono (f.up_within ρ) (a.up_within ρ)

/-- Soundness of checking-by-lifting for the entire reduced core including `fold`. -/
theorem Term.check (e : Term α) {ρ Γ : Env α} (h : ∀ j, ofType (ρ j) (Γ j)) :
    ofType (e.eval ρ) (e.up.eval Γ) :=
  within_trans (e.up_within ρ) (e.up.mono h)

/-! ## 9. Derived Formers and Irreducibility -/

/-- Ascription `e :: T` is strictly definable as `((x :: T) => x) e`. -/
def ascribe (e T : Term α) : Term α := .app (.lam T (.var 0)) e

theorem ascribe_eval (e T : Term α) (ρ : Env α) :
    (ascribe e T).eval ρ = fun u => e.eval ρ u ∧ T.eval ρ (liftW u) := by
  unfold ascribe
  rw [Term.beta]
  ext u; constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨⟨u, h⟩, h⟩

/-- `def_` is strictly non-strict in `!`, whereas `app (lam ...)` annihilates `!`. -/
theorem def_non_strict (ρ : Env α) :
    (Term.def_ (.const zero) (.const one)).eval ρ = one := rfl

theorem app_lam_strict (D : Term α) (ρ : Env α) :
    (Term.app (.lam D (.const one)) (.const zero)).eval ρ = zero := by
  rw [Term.beta]
  ext b; constructor
  · rintro ⟨⟨_, h, _⟩, _⟩; exact h
  · intro h; exact h.elim

/-! ## 10. Replacing `iterate` with `fold` and Recursive Types (`μ`) -/

/-- A function whose steps all require at least one input (holds for every `graph`). -/
def StrictF (F : Lang α) : Prop :=
  ∀ w s, F w → steps w = some s → ∀ p ∈ s, p.1 ≠ []

theorem StrictF_graph (D : Lang α) (f : Lang α → Lang α) : StrictF (graph D f) := by
  rintro w s ⟨β, b, rfl, hne, _, _⟩ hs p hp
  simp [steps] at hs; subst hs
  simp only [List.mem_singleton] at hp; subst hp
  exact hne

theorem prodList_nonempty : ∀ B : List (List (Word α)), (∀ β ∈ B, β ≠ []) →
    ∃ u, u ∈ prodList B
  | [], _ => ⟨[], by simp [prodList]⟩
  | β :: B, h => by
    have hβ : β ≠ [] := h β (by simp)
    obtain ⟨u, hu⟩ : ∃ u, u ∈ β := by
      cases β with
      | nil => exact (hβ rfl).elim
      | cons u _ => exact ⟨u, by simp⟩
    obtain ⟨v, hv⟩ := prodList_nonempty B (fun γ hγ => h γ (by simp [hγ]))
    exact ⟨u ++ v, by simp only [prodList, List.mem_flatMap, List.mem_map]; exact ⟨u, hu, v, hv, rfl⟩⟩

theorem Apply_zero_right {F : Lang α} (hF : StrictF F) : Apply F zero = zero := by
  ext r; constructor
  · rintro ⟨w, s, hw, hs, hprod, _⟩
    have hall : ∀ β ∈ s.map Prod.fst, β ≠ [] := by
      intro β hβ
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hβ
      exact hF w s hw hs p hp
    obtain ⟨u, hu⟩ := prodList_nonempty _ hall
    exact hprod u hu
  · intro h; exact h.elim

theorem Apply_sum_left (F G X : Lang α) : Apply (sum F G) X = sum (Apply F X) (Apply G X) := by
  ext r; constructor
  · rintro ⟨w, s, hw | hw, hs, hprod, hr⟩
    · exact Or.inl ⟨w, s, hw, hs, hprod, hr⟩
    · exact Or.inr ⟨w, s, hw, hs, hprod, hr⟩
  · rintro (⟨w, s, hw, hs, hprod, hr⟩ | ⟨w, s, hw, hs, hprod, hr⟩)
    · exact ⟨w, s, Or.inl hw, hs, hprod, hr⟩
    · exact ⟨w, s, Or.inr hw, hs, hprod, hr⟩

/-- Strip a leading literal tag `tag@n` from every word (in-language: side-by-side `(_ :: tag@(n+1)) => (), (x :: Any) => x`). -/
def tailOf (tag : α) (n : Nat) (X : Lang α) : Lang α :=
  fun w => X (.lit tag n :: w)

theorem Lin_tailOf (tag : α) (n : Nat) : Lin (tailOf tag n) := by
  intro X w; constructor
  · intro h; exact ⟨.lit tag n :: w, h, rfl⟩
  · rintro ⟨u, hu, h⟩; unfold tailOf single at h; unfold tailOf; rw [h]; exact hu

theorem tailOf_tup_atom (tag : α) (n : Nat) (X : Lang α) :
    tailOf tag n (tup (atom tag n) X) = X := by
  ext w; constructor
  · rintro ⟨u, v, hu, hv, h⟩
    cases hu; simp at h; rw [h]; exact hv
  · intro h; exact ⟨[.lit tag n], w, rfl, h, rfl⟩

/-- `iterN F Z k = F^k(Z)`, the reference specification of `iterate k F Z`. -/
def iterN (F Z : Lang α) : Nat → Lang α
  | 0 => Z
  | k + 1 => Apply F (iterN F Z k)

/-- Peano box-chain encoding of `k : Nat` at level `n`: `0 ↦ {#z@n}`, `k+1 ↦ {#s@n, natWord k}`. -/
def natWord (zTag sTag : α) (n : Nat) : Nat → Word α
  | 0 => [.box [.lit zTag n]]
  | k + 1 => [.box (.lit sTag n :: natWord zTag sTag n k)]

def natBox (zTag sTag : α) (n k : Nat) : Lang α :=
  single (natWord zTag sTag n k)

theorem liftW_natWord (zTag sTag : α) (n : Nat) : ∀ k : Nat,
    liftW (natWord zTag sTag n k) = natWord zTag sTag (n + 1) k
  | 0 => by simp [natWord, liftW, Letter.lift]
  | k + 1 => by
    have ih := liftW_natWord zTag sTag n k
    simp only [natWord]
    rw [liftW_box, liftW_cons, ih]
    simp [Letter.lift]

/-- The `fold` handler that implements `iterate`: `(#z => Z) | (#s, x => F x)`. -/
def iterHandler (zTag sTag : α) (n : Nat) (F Z : Lang α) : Lang α :=
  sum
    (graph (atom zTag (n + 1)) (fun _ => Z))
    (graph (tup (atom sTag (n + 1)) everything) (fun X => Apply F (tailOf sTag n X)))

theorem iterHandler_zero {zTag sTag : α} (hneq : zTag ≠ sTag) (n : Nat) (F Z : Lang α) :
    Apply (iterHandler zTag sTag n F Z) (atom zTag n) = Z := by
  unfold iterHandler
  rw [Apply_sum_left]
  have h1 : Apply (graph (atom zTag (n + 1)) (fun _ => Z)) (atom zTag n) = Z := by
    rw [Apply_graph (Cont_const Z)]
    ext b; constructor
    · rintro ⟨_, hb⟩; exact hb
    · intro hb; refine ⟨⟨[.lit zTag n], rfl, ?_⟩, hb⟩
      simp [atom, single, liftW, Letter.lift]
  have h2 : Apply (graph (tup (atom sTag (n + 1)) everything)
      (fun X => Apply F (tailOf sTag n X))) (atom zTag n) = zero := by
    rw [Apply_graph (Cont_apply (Cont_const F) (Cont_lin Cont_id (Lin_tailOf sTag n)))]
    ext b; constructor
    · rintro ⟨⟨u, hu, u', v', hu', _, hsplit⟩, _⟩
      cases hu; cases hu'
      simp [liftW, Letter.lift] at hsplit
      exact hneq hsplit.1
    · intro h; exact h.elim
  rw [h1, h2]
  ext b; simp [sum, zero]

theorem iterHandler_succ {zTag sTag : α} (hneq : zTag ≠ sTag) (n : Nat)
    {F : Lang α} (hF : StrictF F) (Z X : Lang α) :
    Apply (iterHandler zTag sTag n F Z) (tup (atom sTag n) X) = Apply F X := by
  unfold iterHandler
  rw [Apply_sum_left]
  have h1 : Apply (graph (atom zTag (n + 1)) (fun _ => Z)) (tup (atom sTag n) X) = zero := by
    rw [Apply_graph (Cont_const Z)]
    ext b; constructor
    · rintro ⟨⟨_, ⟨u, v, hu, _, rfl⟩, hD⟩, _⟩
      cases hu
      simp [atom, single, liftW, Letter.lift] at hD
      exact hneq hD.1.symm
    · intro h; exact h.elim
  have h2 : Apply (graph (tup (atom sTag (n + 1)) everything)
      (fun Y => Apply F (tailOf sTag n Y))) (tup (atom sTag n) X) = Apply F X := by
    rw [Apply_graph (Cont_apply (Cont_const F) (Cont_lin Cont_id (Lin_tailOf sTag n)))]
    have hfilt : (fun u => tup (atom sTag n) X u ∧ tup (atom sTag (n + 1)) everything (liftW u))
        = tup (atom sTag n) X := by
      ext u; constructor
      · intro h; exact h.1
      · intro hu
        refine ⟨hu, ?_⟩
        obtain ⟨a, v, ha, hv, rfl⟩ := hu
        cases ha
        refine ⟨[.lit sTag (n + 1)], liftW v, rfl, trivial, ?_⟩
        simp [liftW, Letter.lift]
    rw [hfilt, tailOf_tup_atom]
    ext b; constructor
    · rintro ⟨_, hb⟩; exact hb
    · intro hb
      refine ⟨?_, hb⟩
      by_cases hX : ∃ v, X v
      · obtain ⟨v, hv⟩ := hX
        exact ⟨.lit sTag n :: v, [.lit sTag n], v, rfl, hv, rfl⟩
      · have hXz : X = zero := by ext v; exact ⟨fun hv => (hX ⟨v, hv⟩).elim, fun h => h.elim⟩
        rw [hXz, Apply_zero_right hF] at hb
        exact hb.elim
  rw [h1, h2]
  ext b; simp [sum, zero]

/-- Replacing `iterate` with `fold`: `fold (iterHandler F Z) (natBox k) = F^k(Z)`. -/
theorem fold_natBox {zTag sTag : α} (hneq : zTag ≠ sTag) (n : Nat)
    {F : Lang α} (hF : StrictF F) (Z : Lang α) : ∀ k : Nat,
    fold (iterHandler zTag sTag n F Z) (natBox zTag sTag n k) = iterN F Z k
  | 0 => by
    unfold natBox natWord iterN
    have hbox : single ([.box [.lit zTag n]] : Word α) = box (single [.lit zTag n]) := by
      ext w; simp [box, single]
    rw [hbox, fold_box_single]
    simp only [foldW, foldL, tup_one]
    exact iterHandler_zero hneq n F Z
  | k + 1 => by
    have ih := fold_natBox hneq n hF Z k
    unfold natBox natWord iterN
    have hbox : single ([.box (.lit sTag n :: natWord zTag sTag n k)] : Word α)
        = box (single (.lit sTag n :: natWord zTag sTag n k)) := by
      ext w; simp [box, single]
    rw [hbox, fold_box_single]
    have hstep : foldW (iterHandler zTag sTag n F Z) (.lit sTag n :: natWord zTag sTag n k)
        = tup (atom sTag n) (fold (iterHandler zTag sTag n F Z) (natBox zTag sTag n k)) := by
      simp only [foldW, foldL, atom]
      congr 1
      ext r; constructor
      · intro hr; exact ⟨natWord zTag sTag n k, rfl, hr⟩
      · rintro ⟨w, hw, hr⟩; cases hw; exact hr
    rw [hstep, ih]
    exact iterHandler_succ hneq n hF Z (iterN F Z k)

/-! ### 10.2 Recursive Types (`lfp` / `μ`) and Soundness of `fold` on Recursive Types -/

/-- Least fixed point `μX. B(X)` of a monotone operator `B` (Knaster–Tarski). -/
def lfp (B : Lang α → Lang α) : Lang α :=
  fun w => ∀ T : Lang α, within (B T) T → T w

theorem lfp_ind {B : Lang α → Lang α} {T : Lang α} (h : within (B T) T) :
    within (lfp B) T :=
  fun _ hw => hw T h

theorem lfp_unfold {B : Lang α → Lang α} (hB : ∀ {X Y}, within X Y → within (B X) (B Y)) :
    within (B (lfp B)) (lfp B) :=
  fun w hw _ hT => hT w (hB (lfp_ind hT) w hw)

theorem lfp_fold {B : Lang α → Lang α} (hB : ∀ {X Y}, within X Y → within (B X) (B Y)) :
    within (lfp B) (B (lfp B)) :=
  lfp_ind (hB (lfp_unfold hB))

theorem lfp_eq {B : Lang α → Lang α} (hB : ∀ {X Y}, within X Y → within (B X) (B Y)) :
    lfp B = B (lfp B) :=
  within_antisymm (lfp_fold hB) (lfp_unfold hB)

/-- General fixed-point soundness for `fold` on ANY recursive type `μX. B(X)`:
if folding `B X` stays in `T` whenever folding `X` stays in `T`, then folding `lfp B` stays in `T`. -/
theorem fold_lfp_sound {H T : Lang α} {B : Lang α → Lang α}
    (hStep : ∀ X : Lang α, within (fold H X) T → within (fold H (B X)) T) :
    within (fold H (lfp B)) T := by
  let P : Lang α := fun w => within (foldW H w) T
  have hP : within (fold H P) T := by
    rintro r ⟨w, hw, hr⟩; exact hw r hr
  have hBP : within (B P) P := by
    intro w hw r hr
    exact hStep P hP r ⟨w, hw, hr⟩
  rintro r ⟨w, hw, hr⟩
  exact lfp_ind hBP w hw r hr

/-- `NatTree n = μX. {#z@n} | {#s@n, X}`: the recursive type of Peano box-chains at level `n`. -/
def NatF (zTag sTag : α) (n : Nat) (X : Lang α) : Lang α :=
  sum (box (atom zTag n)) (box (tup (atom sTag n) X))

theorem NatF_mono (zTag sTag : α) (n : Nat) {X Y : Lang α} (h : within X Y) :
    within (NatF zTag sTag n X) (NatF zTag sTag n Y) :=
  sum_mono (within_refl _) (box_mono (tup_within (within_refl _) h))

def NatTree (zTag sTag : α) (n : Nat) : Lang α :=
  lfp (NatF zTag sTag n)

theorem natBox_within_NatTree (zTag sTag : α) (n : Nat) : ∀ k : Nat,
    within (natBox zTag sTag n k) (NatTree zTag sTag n)
  | 0 => by
    intro w hw; cases hw
    exact lfp_unfold (NatF_mono zTag sTag n) _ (Or.inl ⟨[.lit zTag n], rfl, rfl⟩)
  | k + 1 => by
    have ih := natBox_within_NatTree zTag sTag n k
    intro w hw; cases hw
    refine lfp_unfold (NatF_mono zTag sTag n) _ (Or.inr ?_)
    exact ⟨.lit sTag n :: natWord zTag sTag n k,
      ⟨[.lit sTag n], natWord zTag sTag n k, rfl, ih _ rfl, rfl⟩, rfl⟩

theorem natBox_ofType_NatTree (zTag sTag : α) (n k : Nat) :
    ofType (natBox zTag sTag n k) (NatTree zTag sTag (n + 1)) := by
  rintro w ⟨u, hu, rfl⟩
  cases hu
  rw [liftW_natWord]
  exact natBox_within_NatTree zTag sTag (n + 1) k _ rfl

/-- Helper: folding `{X}` is within `Apply H (fold H X)`. -/
theorem fold_box_within (H X : Lang α) :
    within (fold H (box X)) (Apply H (fold H X)) := by
  rintro r ⟨_, ⟨w, hw, rfl⟩, hr⟩
  simp only [foldW, foldL, tup_one] at hr
  exact Apply_mono (within_refl H) (fun v hv => ⟨w, hw, hv⟩) r hr

/-- Fixed-point checking soundness for `iterate` via `fold` on `NatTree`:
if `Z ⊑ T` and `Apply F T ⊑ T`, then folding `NatTree` stays inside `T`. -/
theorem fold_NatTree_sound {zTag sTag : α} (hneq : zTag ≠ sTag) (n : Nat)
    {F : Lang α} (hF : StrictF F) {Z T : Lang α}
    (hZ : within Z T) (hStep : within (Apply F T) T) :
    within (fold (iterHandler zTag sTag n F Z) (NatTree zTag sTag n)) T := by
  apply fold_lfp_sound
  intro X hX
  unfold NatF
  rw [fold_sum]
  intro r hr
  cases hr with
  | inl h =>
    have h1 := fold_box_within (iterHandler zTag sTag n F Z) (atom zTag n) r h
    rw [fold_atom, iterHandler_zero hneq n F Z] at h1
    exact hZ r h1
  | inr h =>
    have h1 := fold_box_within (iterHandler zTag sTag n F Z) (tup (atom sTag n) X) r h
    rw [fold_tup, fold_atom] at h1
    have h2 : Apply (iterHandler zTag sTag n F Z) (tup (atom sTag n) (fold (iterHandler zTag sTag n F Z) X)) r := h1
    rw [iterHandler_succ hneq n hF Z] at h2
    exact hStep r (Apply_mono (within_refl F) hX r h2)

/-- End-to-end type soundness: if `Z :: T` and `(Lift F) T ⊑ T`, then `F^k(Z) :: T` for all `k`. -/
theorem iterN_check {zTag sTag : α} (hneq : zTag ≠ sTag) (n : Nat)
    {F : Lang α} (hF : StrictF F) {Z T : Lang α}
    (hZ : ofType Z T) (hStep : within (Apply (Lift F) T) T) (k : Nat) :
    ofType (iterN F Z k) T := by
  have hLiftF : StrictF (Lift F) := by
    rintro _ s' ⟨w, hw, rfl⟩ hs' p hp
    rw [steps_liftW] at hs'
    cases hs : steps w with
    | none => rw [hs] at hs'; cases hs'
    | some s =>
      rw [hs] at hs'; simp only [Option.map_some, Option.some.injEq] at hs'; subst hs'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      simpa using hF w s hw hs q hq
  have h1 : within (Lift (iterN F Z k)) (fold (iterHandler zTag sTag (n + 1) (Lift F) (Lift Z))
      (NatTree zTag sTag (n + 1))) := by
    rw [← fold_natBox hneq n hF Z k]
    rw [Lift_fold]
    have hH : within (Lift (iterHandler zTag sTag n F Z))
        (iterHandler zTag sTag (n + 1) (Lift F) (Lift Z)) := by
      unfold iterHandler
      rw [Lift_sum]
      apply sum_mono
      · refine Lift_graph_within ?_ (fun _ => within_refl _)
        rintro _ ⟨_, rfl, rfl⟩; simp [atom, single, liftW, Letter.lift]
      · refine Lift_graph_within ?_ (fun X => ?_)
        · rintro _ ⟨_, ⟨a, v, ha, _, rfl⟩, rfl⟩
          cases ha
          refine ⟨[.lit sTag (n + 2)], liftW v, rfl, trivial, ?_⟩
          simp [liftW, Letter.lift]
        · rw [Lift_Apply]
          refine Apply_mono (within_refl _) ?_
          rintro _ ⟨w, hw, rfl⟩
          exact ⟨.lit sTag n :: w, hw, by simp [liftW, Letter.lift]⟩
    exact fold_mono hH (natBox_ofType_NatTree zTag sTag n k)
  exact within_trans h1 (fold_NatTree_sound hneq (n + 1) hLiftF hZ hStep)

end NagelfluhCore
