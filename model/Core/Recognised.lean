import Core.Machine

/-!
# The formers of hedge types are recognised

`Machine.lean` decides `within` between values that a hedge machine recognises. This file gives
a machine for each former of hedge types, so the values written with them are recognised:

| former | here |
|---|---|
| every tuple   `!`   `()` | `recognised_everything`   `recognised_nothing`   `recognised_unit` |
| one atom of given kinds: a name, a base type, a step | `recognised_atomsOf` |
| a box with given labels around a recognised content | `Recognised.boxesOf` |
| `S, T` | `Recognised.tuple` |
| `T*` | `Recognised.star` |
| `S \| T`   `S & T` | `Recognised.sum`   `Recognised.meet`, in `Machine.lean` |
| every atom, at any depth, of given kinds | `recognised_deep` |
| `Any`   `Univ n` | `recognised_anything`   `recognised_univ`, each an instance of the row above |

The last two are recursive types: a machine reads the content of a box with its own states, so
a type that refers to itself inside a box needs nothing more.

Not proved: that every `μX. B X` written with the formers, `X` inside a box, is recognised. The
machine for it is the machine for `B` that, at a box, asks its own accepting states about the
content; only the cases above are carried out.

SPEC section 18.
-/

namespace Nagelfluh

universe u
variable {α : Type u} {A : Alphabet α}

/-! ## Every tuple, `!`, `()` -/

/-- The machine with one state. -/
def Machine.const (A : Alphabet α) (b : Bool) : Machine A where
  State := Unit
  states := [()]
  complete := fun _ => List.mem_singleton.mpr rfl
  nil := ()
  cons _ _ _ := ()
  accept _ := b

/-- [18.4] -/
theorem recognised_everything : Recognised A (everything : Value α) :=
  ⟨Machine.const A true, by ext w; exact ⟨fun _ => trivial, fun _ => rfl⟩⟩

/-- [18.4] -/
theorem recognised_nothing : Recognised A (nothing : Value α) :=
  ⟨Machine.const A false, by ext w; exact ⟨fun h => Bool.noConfusion h, fun h => h.elim⟩⟩

/-- The machine that knows whether the tuple is empty. -/
def Machine.empty (A : Alphabet α) : Machine A where
  State := Bool
  states := [true, false]
  complete := fun q => by cases q <;> simp
  nil := true
  cons _ _ _ := false
  accept q := q

/-- [18.4] -/
theorem recognised_unit : Recognised A (unit : Value α) := by
  refine ⟨Machine.empty A, ?_⟩
  ext w
  cases w with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons a w => exact ⟨fun h => Bool.noConfusion h, fun h => by simp [unit] at h⟩

/-! ## One atom -/

/-- What a machine knows of a tuple's length: `none` when empty, `some good` when it is one
atom, good or not, `some false` when longer. `bump` is one more atom in front. -/
def bump (good : Bool) : Option Bool → Option Bool
  | none => some good
  | some _ => some false

theorem bump_bump (g h : Bool) (s : Option Bool) : bump g (bump h s) = some false := by
  cases s <;> rfl

/-- The tuple is one good atom. -/
def isGood : Option Bool → Bool
  | some true => true
  | _ => false

theorem isGood_some (b : Bool) : isGood (some b) = b := by cases b <;> rfl

/-- A tuple of two atoms or more is not one good atom. -/
theorem not_isGood_bump_bump {g h : Bool} {s : Option Bool} :
    ¬ isGood (bump g (bump h s)) = true := by
  rw [bump_bump]; simp [isGood]

theorem mem_shapes (s : Option Bool) : s ∈ [none, some true, some false] := by
  cases s with
  | none => simp
  | some b => cases b <;> simp

/-- One atom whose kind passes `K`: a name, a base type, a kind of step. -/
def atomsOf (A : Alphabet α) (K : A.Kind → Bool) : Value α :=
  fun w => ∃ a, w = [a] ∧ K (A.kind a) = true

def Machine.oneOf (K : A.Kind → Bool) : Machine A where
  State := Option Bool
  states := [none, some true, some false]
  complete := mem_shapes
  nil := none
  cons k _ r := bump (K k) r
  accept q := isGood q

/-- [18.4] -/
theorem recognised_atomsOf (K : A.Kind → Bool) : Recognised A (atomsOf A K) := by
  refine ⟨Machine.oneOf K, ?_⟩
  ext w
  match w with
  | [] => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, e, _⟩ => by cases e⟩
  | [a] =>
    show isGood (some (K (A.kind a))) = true ↔ _
    rw [isGood_some]
    exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨b, e, h⟩ => by cases e; exact h⟩
  | a :: b :: w =>
    refine ⟨fun h => ?_, fun ⟨_, e, _⟩ => by simp at e⟩
    have h' : isGood (bump (K (A.kind a)) (bump (K (A.kind b)) ((Machine.oneOf K).run w)))
        = true := h
    exact (not_isGood_bump_bump h').elim

/-! ## A box -/

/-- One box whose label's kind passes `K`, around a tuple of `T`. -/
def boxesOf (A : Alphabet α) (K : A.Kind → Bool) (T : Value α) : Value α :=
  fun w => ∃ l u, K (A.ofBox l) = true ∧ T u ∧ w = [Atom.box l u]

/-- Runs `N` on everything, and knows whether the tuple is one box of a good kind whose content
`N` accepts. -/
def Machine.boxOf (K : A.Kind → Bool) (N : Machine A) : Machine A where
  State := N.State × Option Bool
  states := N.states.flatMap fun p => [none, some true, some false].map fun s => (p, s)
  complete := fun (p, s) =>
    List.mem_flatMap.mpr ⟨p, N.complete p, List.mem_map.mpr ⟨s, mem_shapes s, rfl⟩⟩
  nil := (N.nil, none)
  cons k c r := (N.cons k c.1 r.1, bump (K k && N.accept c.1) r.2)
  accept q := isGood q.2

/-- A box of a recognised content is recognised, for kinds that only labels have [18.4]. -/
theorem Recognised.boxesOf {T : Value α} (K : A.Kind → Bool)
    (hK : ∀ k, K k = true → k ∉ A.leafKinds ∧ k ∉ A.stepKinds) (hT : Recognised A T) :
    Recognised A (boxesOf A K T) := by
  obtain ⟨N, rfl⟩ := hT
  refine ⟨Machine.boxOf K N, ?_⟩
  have content₁ : ∀ a : Atom α, ((Machine.boxOf K N).content a).1 = N.content a :=
    Machine.content_map (M := Machine.boxOf K N) (N := N) Prod.fst rfl (fun _ _ _ => rfl)
  ext w
  match w with
  | [] => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, _, _, e⟩ => by cases e⟩
  | [a] =>
    show isGood (some (K (A.kind a) && N.accept ((Machine.boxOf K N).content a).1)) = true ↔ _
    rw [content₁, isGood_some]
    cases a with
    | leaf x n =>
      have hk : K (A.ofLeaf x n) = false := by
        cases h : K (A.ofLeaf x n) with
        | false => rfl
        | true => exact ((hK _ h).1 ((A.leaf_spec _).mpr ⟨x, n, rfl⟩)).elim
      show (K (A.ofLeaf x n) && _) = true ↔ _
      rw [hk]
      exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, _, _, e⟩ => by cases e⟩
    | step β b =>
      have hk : K (A.ofStep β b) = false := by
        cases h : K (A.ofStep β b) with
        | false => rfl
        | true => exact ((hK _ h).2 ((A.step_spec _).mpr ⟨β, b, rfl⟩)).elim
      show (K (A.ofStep β b) && _) = true ↔ _
      rw [hk]
      exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, _, _, e⟩ => by cases e⟩
    | box l u =>
      show (K (A.ofBox l) && N.accept (N.run u)) = true ↔ _
      rw [Bool.and_eq_true_iff]
      exact ⟨fun h => ⟨l, u, h.1, h.2, rfl⟩, fun ⟨_, _, hk, hu, e⟩ => by cases e; exact ⟨hk, hu⟩⟩
  | a :: b :: w =>
    refine ⟨fun h => ?_, fun ⟨_, _, _, _, e⟩ => by simp at e⟩
    have h' : isGood (bump (K (A.kind a) && N.accept ((Machine.boxOf K N).content a).1)
        (bump (K (A.kind b) && N.accept ((Machine.boxOf K N).content b).1)
          ((Machine.boxOf K N).run w).2)) = true := h
    exact (not_isGood_bump_bump h').elim

/-! ## `T*` -/

/-- Runs `N` on everything, and knows whether each atom so far, alone, is accepted by `N`. -/
def Machine.starOf (N : Machine A) : Machine A where
  State := N.State × Bool
  states := N.states.flatMap fun p => [true, false].map fun s => (p, s)
  complete := fun (p, s) =>
    List.mem_flatMap.mpr ⟨p, N.complete p, List.mem_map.mpr ⟨s, by cases s <;> simp, rfl⟩⟩
  nil := (N.nil, true)
  cons k c r := (N.cons k c.1 r.1, r.2 && N.accept (N.cons k c.1 N.nil))
  accept q := q.2

/-- `T*` is recognised when `T` is [18.4]. -/
theorem Recognised.star {T : Value α} (hT : Recognised A T) : Recognised A (star T) := by
  obtain ⟨N, rfl⟩ := hT
  refine ⟨Machine.starOf N, ?_⟩
  have content₁ : ∀ a : Atom α, ((Machine.starOf N).content a).1 = N.content a :=
    Machine.content_map (M := Machine.starOf N) (N := N) Prod.fst rfl (fun _ _ _ => rfl)
  ext w
  show ((Machine.starOf N).run w).2 = true ↔ ∀ a ∈ w, N.value [a]
  induction w with
  | nil => exact ⟨fun _ _ ha => (nomatch ha), fun _ => rfl⟩
  | cons a w ih =>
    show (((Machine.starOf N).run w).2 &&
        N.accept (N.cons (A.kind a) ((Machine.starOf N).content a).1 N.nil)) = true ↔ _
    rw [content₁, Bool.and_eq_true_iff, ih]
    constructor
    · rintro ⟨hw, ha⟩ x hx
      rcases List.mem_cons.mp hx with e | hx
      · rw [e]; exact ha
      · exact hw x hx
    · intro h
      exact ⟨fun x hx => h x (List.mem_cons_of_mem a hx), h a (by simp)⟩

/-! ## `S, T` -/

/-- Functions to `Bool` on a finite type can be compared. -/
def funDecEq {Q : Type} (l : List Q) (hl : ∀ q, q ∈ l) : DecidableEq (Q → Bool) := fun f g =>
  decidable_of_iff (∀ q ∈ l, f q = g q)
    ⟨fun h => funext fun q => h q (hl q), fun h _ _ => h ▸ rfl⟩

/-- Every set of elements of a list, as a function to `Bool`. -/
def allSets {Q : Type} [DecidableEq Q] (l : List Q) : List (Q → Bool) :=
  (subsets l).map fun S q => decide (q ∈ S)

theorem mem_allSets {Q : Type} [DecidableEq Q] {l : List Q} (hl : ∀ q, q ∈ l) (f : Q → Bool) :
    f ∈ allSets l :=
  List.mem_map.mpr ⟨l.filter f, filter_mem_subsets f l, by
    funext q; simp [List.mem_filter, hl q]⟩

/-- Runs `M` and `N` on everything, and keeps the set of states `M` can be in for a first part
of the tuple whose rest `N` accepts. -/
def Machine.join (M N : Machine A) : Machine A where
  State := M.State × N.State × (M.State → Bool)
  decEq := by
    haveI := funDecEq M.states M.complete
    exact inferInstance
  states := M.states.flatMap fun p => N.states.flatMap fun q =>
    (allSets M.states).map fun X => (p, q, X)
  complete := fun (p, q, X) =>
    List.mem_flatMap.mpr ⟨p, M.complete p, List.mem_flatMap.mpr ⟨q, N.complete q,
      List.mem_map.mpr ⟨X, mem_allSets M.complete X, rfl⟩⟩⟩
  nil := (M.nil, N.nil, fun q => decide (q = M.nil) && N.accept N.nil)
  cons k c r :=
    (M.cons k c.1 r.1, N.cons k c.2.1 r.2.1, fun q =>
      (decide (q = M.nil) && N.accept (N.cons k c.2.1 r.2.1)) ||
        M.states.any fun x => r.2.2 x && decide (M.cons k c.1 x = q))
  accept q := M.states.any fun x => q.2.2 x && M.accept x

/-- `S, T` is recognised when `S` and `T` are [18.4]. -/
theorem Recognised.tuple {S T : Value α} (hS : Recognised A S) (hT : Recognised A T) :
    Recognised A (S ⋅ T) := by
  obtain ⟨M, rfl⟩ := hS
  obtain ⟨N, rfl⟩ := hT
  refine ⟨M.join N, ?_⟩
  have content₁ : ∀ a : Atom α, ((M.join N).content a).1 = M.content a :=
    Machine.content_map (M := M.join N) (N := M) (fun q => q.1) rfl (fun _ _ _ => rfl)
  have content₂ : ∀ a : Atom α, ((M.join N).content a).2.1 = N.content a :=
    Machine.content_map (M := M.join N) (N := N) (fun q => q.2.1) rfl (fun _ _ _ => rfl)
  have run₂ : ∀ w : Tuple α, ((M.join N).run w).2.1 = N.run w :=
    Machine.run_map (M := M.join N) (N := N) (fun q => q.2.1) rfl (fun _ _ _ => rfl)
  have key : ∀ (w : Tuple α) (q : M.State), ((M.join N).run w).2.2 q = true ↔
      ∃ u v, w = u ++ v ∧ M.run u = q ∧ N.accept (N.run v) = true := by
    intro w
    induction w with
    | nil =>
      intro q
      show (decide (q = M.nil) && N.accept N.nil) = true ↔ _
      rw [Bool.and_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨[], [], rfl, rfl, h⟩
      · rintro ⟨u, v, e, rfl, h⟩
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm
        exact ⟨rfl, h⟩
    | cons a w ih =>
      intro q
      show ((decide (q = M.nil) &&
            N.accept (N.cons (A.kind a) ((M.join N).content a).2.1 ((M.join N).run w).2.1)) ||
          M.states.any fun x => ((M.join N).run w).2.2 x &&
            decide (M.cons (A.kind a) ((M.join N).content a).1 x = q)) = true ↔ _
      rw [content₁, content₂, run₂, Bool.or_eq_true_iff, Bool.and_eq_true_iff,
        decide_eq_true_iff, List.any_eq_true]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨x, _, hx⟩)
        · exact ⟨[], a :: w, rfl, rfl, h⟩
        · rw [Bool.and_eq_true_iff, decide_eq_true_iff] at hx
          obtain ⟨u, v, rfl, rfl, hv⟩ := (ih x).mp hx.1
          exact ⟨a :: u, v, rfl, hx.2, hv⟩
      · rintro ⟨u, v, e, rfl, hv⟩
        cases u with
        | nil =>
          simp at e; subst e
          exact Or.inl ⟨rfl, hv⟩
        | cons b u' =>
          simp at e
          obtain ⟨rfl, rfl⟩ := e
          refine Or.inr ⟨M.run u', M.complete _, ?_⟩
          rw [Bool.and_eq_true_iff, decide_eq_true_iff]
          exact ⟨(ih _).mpr ⟨u', v, rfl, rfl, hv⟩, rfl⟩
  ext w
  show (M.states.any fun x => ((M.join N).run w).2.2 x && M.accept x) = true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, _, hx⟩
    rw [Bool.and_eq_true_iff] at hx
    obtain ⟨u, v, rfl, rfl, hv⟩ := (key w x).mp hx.1
    exact ⟨u, v, hx.2, hv, rfl⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    refine ⟨M.run u, M.complete _, ?_⟩
    rw [Bool.and_eq_true_iff]
    exact ⟨(key _ _).mpr ⟨u, v, rfl, rfl, hv⟩, hu⟩

/-! ## A recursive type: every atom at any depth of given kinds -/

mutual
  /-- The atom and, in a box, everything in it at any depth, have a kind that passes `K`. -/
  def Atom.deep (A : Alphabet α) (K : A.Kind → Bool) : Atom α → Prop
    | .leaf x n => K (A.ofLeaf x n) = true
    | .step β b => K (A.ofStep β b) = true
    | .box l u => K (A.ofBox l) = true ∧ deep A K u
  /-- Every atom of the tuple, at any depth, has a kind that passes `K`. -/
  def deep (A : Alphabet α) (K : A.Kind → Bool) : Tuple α → Prop
    | [] => True
    | a :: w => a.deep A K ∧ deep A K w
end

/-- One state: whether everything so far, contents included, is of a good kind. -/
def Machine.deepOf (K : A.Kind → Bool) : Machine A where
  State := Bool
  states := [true, false]
  complete := fun q => by cases q <;> simp
  nil := true
  cons k c r := K k && c && r
  accept q := q

mutual
  theorem Machine.content_deepOf (K : A.Kind → Bool) :
      ∀ a : Atom α, (K (A.kind a) && (Machine.deepOf K).content a) = true ↔ a.deep A K
    | .leaf x n => by
      show (K (A.ofLeaf x n) && true) = true ↔ K (A.ofLeaf x n) = true
      rw [Bool.and_true]
    | .step β b => by
      show (K (A.ofStep β b) && true) = true ↔ K (A.ofStep β b) = true
      rw [Bool.and_true]
    | .box l u => by
      show (K (A.ofBox l) && (Machine.deepOf K).run u) = true ↔ K (A.ofBox l) = true ∧ deep A K u
      exact Bool.and_eq_true_iff.trans (and_congr Iff.rfl (Machine.run_deepOf K u))
  theorem Machine.run_deepOf (K : A.Kind → Bool) :
      ∀ w : Tuple α, (Machine.deepOf K).run w = true ↔ deep A K w
    | [] => ⟨fun _ => trivial, fun _ => rfl⟩
    | a :: w => by
      show (K (A.kind a) && (Machine.deepOf K).content a && (Machine.deepOf K).run w) = true ↔
        a.deep A K ∧ deep A K w
      exact Bool.and_eq_true_iff.trans
        (and_congr (Machine.content_deepOf K a) (Machine.run_deepOf K w))
end

/-- The tuples whose atoms, at any depth, are of given kinds are recognised [18.4]. -/
theorem recognised_deep (K : A.Kind → Bool) : Recognised A (deep A K) :=
  ⟨Machine.deepOf K, by ext w; exact Machine.run_deepOf K w⟩

mutual
  theorem Atom.deep_iff_onLevel {K : A.Kind → Bool} {n : Int}
      (hleaf : ∀ x m, K (A.ofLeaf x m) = true ↔ m = n) (hbox : ∀ l, K (A.ofBox l) = true)
      (hstep : ∀ β b, K (A.ofStep β b) = false) :
      ∀ a : Atom α, a.deep A K ↔ a.onLevel n
    | .leaf x m => hleaf x m
    | .step β b => by
      show K (A.ofStep β b) = true ↔ False
      rw [hstep]; simp
    | .box l u => by
      show K (A.ofBox l) = true ∧ deep A K u ↔ onLevel n u
      rw [deep_iff_onLevel hleaf hbox hstep u]
      exact ⟨fun h => h.2, fun h => ⟨hbox l, h⟩⟩
  theorem deep_iff_onLevel {K : A.Kind → Bool} {n : Int}
      (hleaf : ∀ x m, K (A.ofLeaf x m) = true ↔ m = n) (hbox : ∀ l, K (A.ofBox l) = true)
      (hstep : ∀ β b, K (A.ofStep β b) = false) :
      ∀ w : Tuple α, deep A K w ↔ onLevel n w
    | [] => Iff.rfl
    | a :: w => by
      show a.deep A K ∧ deep A K w ↔ a.onLevel n ∧ onLevel n w
      rw [Atom.deep_iff_onLevel hleaf hbox hstep a, deep_iff_onLevel hleaf hbox hstep w]
end

/-- `Univ n` is recognised over an alphabet that tells the names on level `n + 1` and the
labels from everything else [18.4]. -/
theorem recognised_univ {K : A.Kind → Bool} {n : Int}
    (hleaf : ∀ x m, K (A.ofLeaf x m) = true ↔ m = n + 1) (hbox : ∀ l, K (A.ofBox l) = true)
    (hstep : ∀ β b, K (A.ofStep β b) = false) : Recognised A (univ n : Value α) := by
  have h : (univ n : Value α) = deep A K := by
    ext w; exact (deep_iff_onLevel hleaf hbox hstep w).symm
  rw [h]; exact recognised_deep K

mutual
  theorem Atom.deep_iff_isData {K : A.Kind → Bool} (hleaf : ∀ x m, K (A.ofLeaf x m) = true)
      (hbox : ∀ l, K (A.ofBox l) = true) (hstep : ∀ β b, K (A.ofStep β b) = false) :
      ∀ a : Atom α, a.deep A K ↔ a.isData
    | .leaf x m => ⟨fun _ => trivial, fun _ => hleaf x m⟩
    | .step β b => by
      show K (A.ofStep β b) = true ↔ False
      rw [hstep]; simp
    | .box l u => by
      show K (A.ofBox l) = true ∧ deep A K u ↔ isData u
      rw [deep_iff_isData hleaf hbox hstep u]
      exact ⟨fun h => h.2, fun h => ⟨hbox l, h⟩⟩
  theorem deep_iff_isData {K : A.Kind → Bool} (hleaf : ∀ x m, K (A.ofLeaf x m) = true)
      (hbox : ∀ l, K (A.ofBox l) = true) (hstep : ∀ β b, K (A.ofStep β b) = false) :
      ∀ w : Tuple α, deep A K w ↔ isData w
    | [] => Iff.rfl
    | a :: w => by
      show a.deep A K ∧ deep A K w ↔ a.isData ∧ isData w
      rw [Atom.deep_iff_isData hleaf hbox hstep a, deep_iff_isData hleaf hbox hstep w]
end

/-- `Any` is recognised over an alphabet that tells the steps from the names and labels [18.4]. -/
theorem recognised_anything {K : A.Kind → Bool} (hleaf : ∀ x m, K (A.ofLeaf x m) = true)
    (hbox : ∀ l, K (A.ofBox l) = true) (hstep : ∀ β b, K (A.ofStep β b) = false) :
    Recognised A (anything : Value α) := by
  have h : (anything : Value α) = deep A K := by
    ext w; exact (deep_iff_isData hleaf hbox hstep w).symm
  rw [h]; exact recognised_deep K

end Nagelfluh
