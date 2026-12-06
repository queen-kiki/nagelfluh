import Core.Linear

/-!
# Universes and run types

Data is what holds no function: a name, or a box of data. An atom is on level `n` when it is
data and every name in it, at any depth, has level `n`. A step is on no level.

The types that hold "anything" hold any data:

| written | here | its tuples |
|---|---|---|
| `Atom` | `anyAtom` | every tuple of one atom of data |
| `Atom@n` | `atomOn n` | every tuple of one atom on level `n` |
| `T*` | `star T` | every tuple whose atoms are each in `T` |
| `Any` | `anything` | every tuple of data; it is `Atom*` |
| `Univ n` | `univ n` | every tuple on level `n + 1`; it is `Atom@(n+1)*` |

None of them holds a function. A function has a type only from an arrow (`Arrow.lean`), so no
type holds every function, and no function can be given to itself (`self_application`).

`everything` is every tuple, functions included. It is the top of the order `⊑`, and not a type
the language can write.

Because levels have no bottom, `lift Any = Any` and `lift (Univ n) = Univ (n+1)` hold exactly.
Opening a box of one of these types gives a type of the same kind (`unbox_anyAtom`,
`unbox_atomOn`, `unbox_univ`).

SPEC section 10.
-/

namespace Nagelfluh

universe u
variable {α : Type u}

/-! ## On a level -/

mutual
  /-- The atom holds no function: a name, or a box of data [10.1]. -/
  def Atom.isData : Atom α → Prop
    | .leaf _ _ => True
    | .box _ w => isData w
    | .step _ _ => False
  /-- Every atom of the tuple is data [10.1]. -/
  def isData : Tuple α → Prop
    | [] => True
    | a :: w => a.isData ∧ isData w
end

mutual
  /-- The atom is data and every name in it, at any depth, has level `n` [10.1]. -/
  def Atom.onLevel (n : Int) : Atom α → Prop
    | .leaf _ m => m = n
    | .box _ w => onLevel n w
    | .step _ _ => False
  /-- Every atom of the tuple is on level `n` [10.1]. -/
  def onLevel (n : Int) : Tuple α → Prop
    | [] => True
    | a :: w => a.onLevel n ∧ onLevel n w
end

theorem isData_iff : ∀ w : Tuple α, isData w ↔ ∀ a ∈ w, a.isData
  | [] => by simp [isData]
  | a :: w => by simp [isData, isData_iff w]

mutual
  /-- What is on a level is data. -/
  theorem Atom.isData_of_onLevel (n : Int) : ∀ a : Atom α, a.onLevel n → a.isData
    | .leaf _ _, _ => trivial
    | .box _ w, h => isData_of_onLevel n w h
    | .step _ _, h => h
  theorem isData_of_onLevel (n : Int) : ∀ w : Tuple α, onLevel n w → isData w
    | [], _ => trivial
    | a :: w, h => ⟨Atom.isData_of_onLevel n a h.1, isData_of_onLevel n w h.2⟩
end

mutual
  /-- Moving the levels of data gives data. -/
  theorem Atom.isData_shift (k : Int) : ∀ a : Atom α, (a.shift k).isData ↔ a.isData
    | .leaf _ _ => Iff.rfl
    | .box _ w => by
      simp only [Atom.shift, Atom.isData]; exact isData_shiftT k w
    | .step _ _ => Iff.rfl
  theorem isData_shiftT (k : Int) : ∀ w : Tuple α, isData (shiftT k w) ↔ isData w
    | [] => Iff.rfl
    | a :: w => by
      simp only [shiftT, isData]; rw [Atom.isData_shift k a, isData_shiftT k w]
end

theorem isData_lowerT {w : Tuple α} : isData (lowerT w) ↔ isData w := isData_shiftT (-1) w

theorem onLevel_iff (n : Int) : ∀ w : Tuple α, onLevel n w ↔ ∀ a ∈ w, a.onLevel n
  | [] => by simp [onLevel]
  | a :: w => by simp [onLevel, onLevel_iff n w]

theorem onLevel_append (n : Int) (u v : Tuple α) :
    onLevel n (u ++ v) ↔ onLevel n u ∧ onLevel n v := by
  simp only [onLevel_iff, List.mem_append]
  exact ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

mutual
  /-- Moving an atom by `k` moves the level it is on by `k`. -/
  theorem Atom.onLevel_shift (k n : Int) : ∀ a : Atom α, (a.shift k).onLevel (n + k) ↔ a.onLevel n
    | .leaf _ m => by
      simp only [Atom.shift, Atom.onLevel]
      constructor <;> intro h <;> omega
    | .box _ w => by
      simp only [Atom.shift, Atom.onLevel]; exact onLevel_shiftT k n w
    | .step _ _ => Iff.rfl
  theorem onLevel_shiftT (k n : Int) : ∀ w : Tuple α, onLevel (n + k) (shiftT k w) ↔ onLevel n w
    | [] => by simp [shiftT, onLevel]
    | a :: w => by
      simp only [shiftT, onLevel]; rw [Atom.onLevel_shift k n a, onLevel_shiftT k n w]
end

theorem onLevel_liftT {n : Int} {w : Tuple α} : onLevel (n + 1) (liftT w) ↔ onLevel n w :=
  onLevel_shiftT 1 n w

theorem onLevel_lowerT {n : Int} {w : Tuple α} : onLevel n (lowerT w) ↔ onLevel (n + 1) w := by
  have h := onLevel_shiftT (-1) (n + 1) w
  rwa [Int.add_neg_cancel_right] at h

/-! ## The types -/

/-- `Atom`: any one atom of data [10.2]. -/
def anyAtom : Value α := fun w => ∃ a, w = [a] ∧ a.isData

/-- `Atom@n`: any one atom on level `n` [10.3]. -/
def atomOn (n : Int) : Value α := fun w => ∃ a, w = [a] ∧ a.onLevel n

/-- `T*`: every tuple whose atoms are each in `T` [10.4]. -/
def star (T : Value α) : Value α := fun w => ∀ a ∈ w, T [a]

/-- Every tuple, functions included: the top of `⊑`. Not a type of the language [10.7]. -/
def everything : Value α := fun _ => True

/-- `Any`: every tuple of data [10.5]. -/
def anything : Value α := fun w => isData w

/-- `Univ n`: every tuple on level `n + 1`, the type of the values on level `n` [10.6]. -/
def univ (n : Int) : Value α := fun w => onLevel (n + 1) w

/-- `Any = Atom*` [10.8] -/
theorem star_anyAtom : star (anyAtom : Value α) = anything := by
  ext w; rw [anything, isData_iff]; constructor
  · intro h a ha; obtain ⟨b, e, hb⟩ := h a ha; cases e; exact hb
  · intro h a ha; exact ⟨a, rfl, h a ha⟩

/-- Every universe is within `Any` [10.10]. -/
theorem univ_within_anything (n : Int) : (univ n : Value α) ⊑ anything :=
  fun w hw => isData_of_onLevel (n + 1) w hw

/-- [10.7] -/
theorem within_everything (a : Value α) : a ⊑ everything := fun _ _ => trivial

/-- `Univ n = Atom@(n+1)*` [10.9] -/
theorem star_atomOn (n : Int) : star (atomOn (n + 1) : Value α) = univ n := by
  ext w; rw [univ, onLevel_iff]; constructor
  · intro h a ha; obtain ⟨b, e, hb⟩ := h a ha; cases e; exact hb
  · intro h a ha; exact ⟨a, rfl, h a ha⟩

/-- A run of atoms on level `n` is a tuple on level `n`. -/
theorem star_atomOn_iff {n : Int} {w : Tuple α} : star (atomOn n) w ↔ onLevel n w := by
  rw [onLevel_iff]; constructor
  · intro h a ha; obtain ⟨b, e, hb⟩ := h a ha; cases e; exact hb
  · intro h a ha; exact ⟨a, rfl, h a ha⟩

/-- [10.11] -/
theorem star_mono {S T : Value α} (h : S ⊑ T) : star S ⊑ star T :=
  fun _ hw a ha => h _ (hw a ha)

/-- A run type holds the empty tuple [10.12]. -/
theorem unit_within_star (T : Value α) : unit ⊑ star T := by
  intro w hw a ha; cases hw; simp at ha

/-- Two runs side by side are one run: `T*, T* = T*` [10.13]. -/
theorem star_tuple (T : Value α) : star T ⋅ star T = star T := by
  ext w; constructor
  · rintro ⟨u, v, hu, hv, rfl⟩ a ha
    exact (List.mem_append.mp ha).elim (hu a) (hv a)
  · intro h; exact ⟨w, [], h, unit_within_star T [] rfl, by simp⟩

/-! ## `lift` -/

theorem lift_everything : lift (everything : Value α) = everything := rfl

/-- `lift Any = Any` [10.14] -/
theorem lift_anything : lift (anything : Value α) = anything := by
  ext w; exact isData_lowerT

/-- `lift Atom = Atom` [10.14] -/
theorem lift_anyAtom : lift (anyAtom : Value α) = anyAtom := by
  ext w; constructor
  · rintro ⟨a, h, ha⟩
    exact ⟨a.shift 1, by rw [lowerT_eq_iff.mp h, liftT_cons]; rfl, (Atom.isData_shift 1 a).mpr ha⟩
  · rintro ⟨a, rfl, ha⟩
    exact ⟨a.shift (-1), by simp [lowerT, shiftT], (Atom.isData_shift (-1) a).mpr ha⟩

/-- `lift Atom@n = Atom@(n+1)` [10.15] -/
theorem lift_atomOn (n : Int) : lift (atomOn n : Value α) = atomOn (n + 1) := by
  ext w; constructor
  · rintro ⟨a, h, ha⟩
    exact ⟨a.shift 1, by rw [lowerT_eq_iff.mp h, liftT_cons]; rfl,
      (Atom.onLevel_shift 1 n a).mpr ha⟩
  · rintro ⟨a, rfl, ha⟩
    refine ⟨a.shift (-1), by simp [lowerT, shiftT], ?_⟩
    have h := Atom.onLevel_shift (-1) (n + 1) a
    rw [Int.add_neg_cancel_right] at h
    exact h.mpr ha

/-- `lift (T*) = (lift T)*` [10.16] -/
theorem lift_star (T : Value α) : lift (star T) = star (lift T) := by
  ext w; simp [lift, star, lowerT, shiftT_eq_map]

/-- `lift (Univ n) = Univ (n+1)` [10.17] -/
theorem lift_univ (n : Int) : lift (univ n : Value α) = univ (n + 1) := by
  ext w; exact onLevel_lowerT

/-! ## Opening a box -/

theorem unbox_everything (l : Option α) : unbox l (everything : Value α) = everything := rfl

/-- `unbox Any = Any` [10.18] -/
theorem unbox_anything (l : Option α) : unbox l (anything : Value α) = anything := by
  ext w
  show isData [Atom.box l w] ↔ isData w
  simp [isData, Atom.isData]

/-- `unbox Atom = Any` [10.18] -/
theorem unbox_anyAtom (l : Option α) : unbox l (anyAtom : Value α) = anything := by
  ext w; constructor
  · rintro ⟨a, e, ha⟩; cases e; exact ha
  · intro h; exact ⟨_, rfl, h⟩

/-- `unbox Atom@(n+1) = Univ n` [10.19] -/
theorem unbox_atomOn (l : Option α) (n : Int) : unbox l (atomOn (n + 1) : Value α) = univ n := by
  ext w; constructor
  · rintro ⟨a, e, ha⟩; cases e; exact ha
  · intro h; exact ⟨_, rfl, h⟩

/-- A run type holds a box exactly when its content type does [10.20]. -/
theorem unbox_star (l : Option α) (T : Value α) : unbox l (star T) = unbox l T := by
  ext w; simp [unbox, star]

/-- `unbox (Univ n) = Univ n` [10.19] -/
theorem unbox_univ (l : Option α) (n : Int) : unbox l (univ n : Value α) = univ n := by
  rw [← star_atomOn, unbox_star, unbox_atomOn, star_atomOn]

/-! ## Typing in a universe -/

/-- `e :: Univ n` exactly when every tuple of `e` is on level `n` [10.21] -/
theorem ofType_univ {e : Value α} {n : Int} : e ∷ univ n ↔ ∀ w, e w → onLevel n w := by
  rw [ofType_iff_within_lower]
  exact ⟨fun h w hw => onLevel_liftT.mp (h w hw), fun h w hw => onLevel_liftT.mpr (h w hw)⟩

/-- `x@n :: Univ n` [10.22] -/
theorem leaf_ofType_univ (x : α) (n : Int) : leaf x n ∷ univ n :=
  ofType_univ.mpr fun w hw => by cases hw; simp [onLevel, Atom.onLevel]

/-- `P@n within Univ n` [10.23] -/
theorem baseType_within_univ (P : α → Prop) (n : Int) : baseType P n ⊑ univ n := by
  rintro w ⟨x, _, rfl⟩; simp [univ, onLevel, Atom.onLevel]

/-- `P@n :: Univ (n+1)` [10.23] -/
theorem baseType_ofType_univ (P : α → Prop) (n : Int) : baseType P n ∷ univ (n + 1) :=
  ofType_univ.mpr (baseType_within_univ P n)

/-- `Univ n :: Univ (n+1)` [10.24] -/
theorem univ_ofType_univ (n : Int) : (univ n : Value α) ∷ univ (n + 1) :=
  ofType_univ.mpr fun _ h => h

/-- `Univ n :: Univ n` does not hold, as soon as there is one name [10.25]. -/
theorem univ_not_ofType_self (x : α) (n : Int) : ¬ (univ n : Value α) ∷ univ n := by
  intro h
  have h1 : (univ n : Value α) [Atom.leaf x (n + 1)] := by simp [univ, onLevel, Atom.onLevel]
  have h2 := ofType_univ.mp h _ h1
  simp [onLevel, Atom.onLevel] at h2
  omega

/-- `() :: Univ n` for every `n` [10.26] -/
theorem unit_ofType_univ (n : Int) : (unit : Value α) ∷ univ n :=
  ofType_univ.mpr fun w hw => by cases hw; simp [onLevel]

/-- [10.27] -/
theorem tuple_ofType_univ {a b : Value α} {n : Int} (ha : a ∷ univ n) (hb : b ∷ univ n) :
    a ⋅ b ∷ univ n := by
  refine ofType_univ.mpr ?_
  rintro _ ⟨u, v, hu, hv, rfl⟩
  exact (onLevel_append n u v).mpr ⟨ofType_univ.mp ha u hu, ofType_univ.mp hb v hv⟩

/-- A box, labelled or not, is in the universe of what it holds [10.28]. -/
theorem box_ofType_univ {e : Value α} {n : Int} (l : Option α) (h : e ∷ univ n) :
    box l e ∷ univ n := by
  refine ofType_univ.mpr ?_
  rintro _ ⟨u, hu, rfl⟩
  simp only [onLevel, Atom.onLevel, and_true]
  exact ofType_univ.mp h u hu

end Nagelfluh
