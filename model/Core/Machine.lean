import Core.Hedge

/-!
# Hedge machines: `within` can be decided

A hedge machine reads a tuple from its end to its start and is in one of finitely many states.
Before it reads a box it has read the content of the box, with the same states. It cannot see
an atom itself, only its kind: an alphabet sorts the names, the labels and the steps into
finitely many kinds.

A value is recognised when it is the set of tuples a machine ends on an accepting state for.
For recognised values:

- `&`, `|` and "not in" give recognised values (`Recognised.meet`, `Recognised.sum`,
  `Recognised.compl`);
- whether one is `!`, whether one is within another, and whether two are equal can be decided
  (`Machine.decideInhabited`, `Machine.decideWithin`, `Machine.decideEq`).

The decision looks at every set of states, which is slow and simple. It shows that the question
can be decided, not how a kernel should decide it.

`Recognised.lean` shows that the formers of hedge types give recognised values.

SPEC section 18.
-/

namespace Nagelfluh

universe u
variable {α : Type u}

/-! ## Kinds of atom -/

/-- A sorting of the atoms into kinds: a name by its name and level, a box by its label, a step
as a whole. The lists say which kinds have an atom [18.1]. -/
structure Alphabet (α : Type u) where
  Kind : Type
  ofLeaf : α → Int → Kind
  ofBox : Option α → Kind
  ofStep : List (Tuple α) → Tuple α → Kind
  leafKinds : List Kind
  boxKinds : List Kind
  stepKinds : List Kind
  leaf_spec : ∀ k, k ∈ leafKinds ↔ ∃ x n, ofLeaf x n = k
  box_spec : ∀ k, k ∈ boxKinds ↔ ∃ l, ofBox l = k
  step_spec : ∀ k, k ∈ stepKinds ↔ ∃ β b, ofStep β b = k

/-- The kind of an atom. A box has the kind of its label, whatever it holds. -/
def Alphabet.kind (A : Alphabet α) : Atom α → A.Kind
  | .leaf x n => A.ofLeaf x n
  | .box l _ => A.ofBox l
  | .step β b => A.ofStep β b

variable {A : Alphabet α}

/-! ## Machines -/

/-- A hedge machine over an alphabet [18.1]. -/
structure Machine (A : Alphabet α) where
  State : Type
  [decEq : DecidableEq State]
  /-- Every state. -/
  states : List State
  complete : ∀ q, q ∈ states
  /-- The state for the empty tuple. -/
  nil : State
  /-- The state after one more atom in front: from its kind, the state for its content, and the
  state for the rest. -/
  cons : A.Kind → State → State → State
  accept : State → Bool

attribute [instance] Machine.decEq

mutual
  /-- The state for the content of an atom: of a box what is in it, else the empty tuple. -/
  def Machine.content (M : Machine A) : Atom α → M.State
    | .leaf _ _ => M.nil
    | .step _ _ => M.nil
    | .box _ u => M.run u
  /-- The state a machine ends on for a tuple. -/
  def Machine.run (M : Machine A) : Tuple α → M.State
    | [] => M.nil
    | a :: w => M.cons (A.kind a) (M.content a) (M.run w)
end

theorem Machine.run_nil (M : Machine A) : M.run ([] : Tuple α) = M.nil := rfl

theorem Machine.run_cons (M : Machine A) (a : Atom α) (w : Tuple α) :
    M.run (a :: w) = M.cons (A.kind a) (M.content a) (M.run w) := rfl

/-- The value a machine recognises: the tuples it accepts [18.1]. -/
def Machine.value (M : Machine A) : Value α := fun w => M.accept (M.run w) = true

/-- A value some machine over `A` recognises [18.1]. -/
def Recognised (A : Alphabet α) (T : Value α) : Prop := ∃ M : Machine A, M.value = T

mutual
  theorem Machine.content_map {M N : Machine A} (f : M.State → N.State) (hnil : f M.nil = N.nil)
      (hcons : ∀ k c r, f (M.cons k c r) = N.cons k (f c) (f r)) :
      ∀ a : Atom α, f (M.content a) = N.content a
    | .leaf _ _ => hnil
    | .step _ _ => hnil
    | .box _ u => Machine.run_map f hnil hcons u
  /-- A map of states that keeps `nil` and `cons` keeps the runs. -/
  theorem Machine.run_map {M N : Machine A} (f : M.State → N.State) (hnil : f M.nil = N.nil)
      (hcons : ∀ k c r, f (M.cons k c r) = N.cons k (f c) (f r)) :
      ∀ w : Tuple α, f (M.run w) = N.run w
    | [] => hnil
    | a :: w => by
      rw [Machine.run_cons, Machine.run_cons, hcons, Machine.content_map f hnil hcons a,
        Machine.run_map f hnil hcons w]
end

/-! ## Deciding what holds of every run -/

/-- A set of states that holds the empty tuple's state and, with the states of a content and of
a rest, the state of the longer tuple. -/
def Machine.Closed (M : Machine A) (R : List M.State) : Prop :=
  M.nil ∈ R ∧
  (∀ k ∈ A.leafKinds, ∀ r ∈ R, M.cons k M.nil r ∈ R) ∧
  (∀ k ∈ A.stepKinds, ∀ r ∈ R, M.cons k M.nil r ∈ R) ∧
  (∀ k ∈ A.boxKinds, ∀ c ∈ R, ∀ r ∈ R, M.cons k c r ∈ R)

instance (M : Machine A) (R : List M.State) : Decidable (M.Closed R) := by
  unfold Machine.Closed; exact inferInstance

mutual
  theorem Machine.content_mem (M : Machine A) {R : List M.State} (h : M.Closed R) :
      ∀ a : Atom α, M.content a ∈ R
    | .leaf _ _ => h.1
    | .step _ _ => h.1
    | .box _ u => M.run_mem h u
  /-- Every run ends in a closed set. -/
  theorem Machine.run_mem (M : Machine A) {R : List M.State} (h : M.Closed R) :
      ∀ w : Tuple α, M.run w ∈ R
    | [] => h.1
    | .leaf x n :: w => h.2.1 _ ((A.leaf_spec _).mpr ⟨x, n, rfl⟩) _ (M.run_mem h w)
    | .step β b :: w => h.2.2.1 _ ((A.step_spec _).mpr ⟨β, b, rfl⟩) _ (M.run_mem h w)
    | .box l u :: w =>
      h.2.2.2 _ ((A.box_spec _).mpr ⟨l, rfl⟩) _ (M.content_mem h (.box l u)) _ (M.run_mem h w)
end

/-- Every part of a list. -/
def subsets {Q : Type} : List Q → List (List Q)
  | [] => [[]]
  | a :: l => subsets l ++ (subsets l).map (a :: ·)

theorem filter_mem_subsets {Q : Type} (p : Q → Bool) : ∀ l : List Q, l.filter p ∈ subsets l
  | [] => by simp [subsets]
  | a :: l => by
    have ih := filter_mem_subsets p l
    by_cases h : p a = true
    · rw [List.filter_cons_of_pos h]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
    · rw [List.filter_cons_of_neg h]
      exact List.mem_append_left _ ih

/-- Something holds of every run exactly when it holds on some closed set of states. -/
theorem Machine.forall_run_iff (M : Machine A) (P : M.State → Bool) :
    (∀ w : Tuple α, P (M.run w) = true) ↔
      ∃ R, R ∈ subsets M.states ∧ M.Closed R ∧ ∀ q ∈ R, P q = true := by
  constructor
  · intro h
    classical
    let R := M.states.filter fun q => decide (∃ w : Tuple α, M.run w = q)
    have mem : ∀ w : Tuple α, M.run w ∈ R := fun w =>
      List.mem_filter.mpr ⟨M.complete _, decide_eq_true ⟨w, rfl⟩⟩
    have reach : ∀ q, q ∈ R → ∃ w : Tuple α, M.run w = q := fun q hq =>
      of_decide_eq_true (List.mem_filter.mp hq).2
    refine ⟨R, filter_mem_subsets _ _, ⟨mem [], ?_, ?_, ?_⟩, ?_⟩
    · intro k hk r hr
      obtain ⟨x, n, rfl⟩ := (A.leaf_spec k).mp hk
      obtain ⟨w, rfl⟩ := reach r hr
      exact mem (Atom.leaf x n :: w)
    · intro k hk r hr
      obtain ⟨β, b, rfl⟩ := (A.step_spec k).mp hk
      obtain ⟨w, rfl⟩ := reach r hr
      exact mem (Atom.step β b :: w)
    · intro k hk c hc r hr
      obtain ⟨l, rfl⟩ := (A.box_spec k).mp hk
      obtain ⟨u, rfl⟩ := reach c hc
      obtain ⟨w, rfl⟩ := reach r hr
      exact mem (Atom.box l u :: w)
    · intro q hq
      obtain ⟨w, rfl⟩ := reach q hq
      exact h w
  · rintro ⟨R, _, hR, hP⟩ w
    exact hP _ (M.run_mem hR w)

/-- Whether something holds of every run can be decided. -/
instance Machine.decideForall (M : Machine A) (P : M.State → Bool) :
    Decidable (∀ w : Tuple α, P (M.run w) = true) :=
  decidable_of_iff _ (M.forall_run_iff P).symm

/-! ## Two machines side by side -/

/-- Two machines run together; `f` says what to accept from what each accepts. -/
def Machine.pair (M N : Machine A) (f : Bool → Bool → Bool) : Machine A where
  State := M.State × N.State
  states := M.states.flatMap fun p => N.states.map fun q => (p, q)
  complete := fun (p, q) =>
    List.mem_flatMap.mpr ⟨p, M.complete p, List.mem_map.mpr ⟨q, N.complete q, rfl⟩⟩
  nil := (M.nil, N.nil)
  cons k c r := (M.cons k c.1 r.1, N.cons k c.2 r.2)
  accept q := f (M.accept q.1) (N.accept q.2)

theorem Machine.run_pair (M N : Machine A) (f : Bool → Bool → Bool) (w : Tuple α) :
    (M.pair N f).run w = (M.run w, N.run w) :=
  Prod.ext (Machine.run_map (M := M.pair N f) (N := M) Prod.fst rfl (fun _ _ _ => rfl) w)
    (Machine.run_map (M := M.pair N f) (N := N) Prod.snd rfl (fun _ _ _ => rfl) w)

theorem Machine.value_pair (M N : Machine A) (f : Bool → Bool → Bool) (w : Tuple α) :
    (M.pair N f).value w ↔ f (M.accept (M.run w)) (N.accept (N.run w)) = true := by
  show f (M.accept ((M.pair N f).run w).1) (N.accept ((M.pair N f).run w).2) = true ↔ _
  rw [Machine.run_pair]

/-- The tuples not in `T`. -/
def compl (T : Value α) : Value α := fun w => ¬ T w

/-- `S & T` is recognised when `S` and `T` are [18.2]. -/
theorem Recognised.meet {S T : Value α} (hS : Recognised A S) (hT : Recognised A T) :
    Recognised A (S ⊓ T) := by
  obtain ⟨M, rfl⟩ := hS
  obtain ⟨N, rfl⟩ := hT
  refine ⟨M.pair N (· && ·), ?_⟩
  ext w; rw [Machine.value_pair]
  exact Bool.and_eq_true_iff

/-- `S | T` is recognised when `S` and `T` are [18.2]. -/
theorem Recognised.sum {S T : Value α} (hS : Recognised A S) (hT : Recognised A T) :
    Recognised A (S ⊔ T) := by
  obtain ⟨M, rfl⟩ := hS
  obtain ⟨N, rfl⟩ := hT
  refine ⟨M.pair N (· || ·), ?_⟩
  ext w; rw [Machine.value_pair]
  exact Bool.or_eq_true_iff

/-- What is not in `T` is recognised when `T` is [18.2]. -/
theorem Recognised.compl {T : Value α} (hT : Recognised A T) : Recognised A (compl T) := by
  obtain ⟨M, rfl⟩ := hT
  refine ⟨M.pair M (fun a _ => !a), ?_⟩
  ext w; rw [Machine.value_pair]
  show (!M.accept (M.run w)) = true ↔ ¬ M.accept (M.run w) = true
  cases M.accept (M.run w) <;> simp

/-! ## What can be decided -/

theorem not_or_eq_true_iff (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp

/-- Whether one recognised value is within another can be decided [18.3]. -/
instance Machine.decideWithin (M N : Machine A) : Decidable (M.value ⊑ N.value) :=
  let P : M.State × N.State → Bool := fun q => !M.accept q.1 || N.accept q.2
  letI : Decidable (∀ w : Tuple α, P ((M.pair N (· && ·)).run w) = true) :=
    Machine.decideForall (M.pair N (· && ·)) P
  decidable_of_iff (∀ w : Tuple α, P ((M.pair N (· && ·)).run w) = true)
    (by
      constructor
      · intro h w hw
        have hw' := h w
        rw [Machine.run_pair] at hw'
        exact (not_or_eq_true_iff _ _).mp hw' hw
      · intro h w
        rw [Machine.run_pair]
        exact (not_or_eq_true_iff _ _).mpr (h w))

/-- Whether two recognised values are equal can be decided [18.3]. -/
instance Machine.decideEq (M N : Machine A) : Decidable (M.value = N.value) :=
  decidable_of_iff (M.value ⊑ N.value ∧ N.value ⊑ M.value)
    ⟨fun h => within_antisymm h.1 h.2, fun h => h ▸ ⟨within_refl _, within_refl _⟩⟩

/-- Whether a recognised value has a tuple, that is, is not `!`, can be decided [18.3]. -/
instance Machine.decideInhabited (M : Machine A) : Decidable (Inhabited M.value) :=
  let P : M.State → Bool := fun q => !M.accept q
  letI : Decidable (∀ w : Tuple α, P (M.run w) = true) := Machine.decideForall M P
  decidable_of_iff (¬ ∀ w : Tuple α, P (M.run w) = true)
    (by
      constructor
      · intro h
        obtain ⟨w, hw⟩ := Classical.not_forall.mp h
        refine ⟨w, ?_⟩
        show M.accept (M.run w) = true
        cases hq : M.accept (M.run w) with
        | true => rfl
        | false => exact (hw (by show (!M.accept (M.run w)) = true; rw [hq]; rfl)).elim
      · rintro ⟨w, hw⟩ h
        have hw' : (!M.accept (M.run w)) = true := h w
        have hw'' : M.accept (M.run w) = true := hw
        rw [hw''] at hw'
        exact Bool.noConfusion hw')

end Nagelfluh
