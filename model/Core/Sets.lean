import Core.Fold
import Core.Evaluator

/-!
# The sets of tuples are data

The evaluator (`Evaluator.lean`) runs on any data that keeps the laws of `Evaluator.Data`, and
everything proved about it is proved from those laws. This file shows that the values of
`Value.lean`, sets of tuples, keep them: with `within` as the order, `!` as the least element,
`&` and `|`, moving levels, least fixed points and `fold`. So the laws can be kept, by the
meaning the language has, and what is proved of the evaluator is proved of that meaning.

`fold` on data is given a function from values to values. The evaluator's laws ask nothing of
that function, so the fold here closes it first: `up h x` is all `h` gives for a part of `x`.
For a function that gives more for more, `up h` is `h` (`up_of_mono`), and for a function
value `F` the fold is the `fold F` of `Fold.lean` (`foldWith_app`).

SPEC section 30.
-/

namespace Nagelfluh

variable {α : Type}

/-! ## Moving any number of levels -/

/-- `a` moved `k` levels [30.1]. -/
def moved (k : Int) (a : Value α) : Value α := fun w => a (shiftT (-k) w)

theorem shiftT_cancel (k : Int) (w : Tuple α) : shiftT (-k) (shiftT k w) = w := by
  rw [shiftT_shiftT, Int.add_right_neg, shiftT_zero]

theorem shiftT_cancel' (k : Int) (w : Tuple α) : shiftT k (shiftT (-k) w) = w := by
  rw [shiftT_shiftT, Int.add_left_neg, shiftT_zero]

theorem moved_zero (a : Value α) : moved 0 a = a := by
  ext; simp [moved, shiftT_zero]

theorem moved_moved (j k : Int) (a : Value α) : moved k (moved j a) = moved (j + k) a := by
  ext w
  show a (shiftT (-j) (shiftT (-k) w)) ↔ a (shiftT (-(j + k)) w)
  rw [shiftT_shiftT, show -k + -j = -(j + k) by omega]

theorem moved_cancel (k : Int) (a : Value α) : moved (-k) (moved k a) = a := by
  rw [moved_moved, Int.add_right_neg, moved_zero]

theorem moved_cancel' (k : Int) (a : Value α) : moved k (moved (-k) a) = a := by
  rw [moved_moved, Int.add_left_neg, moved_zero]

theorem moved_mono (k : Int) {a b : Value α} (h : a ⊑ b) : moved k a ⊑ moved k b :=
  fun _ hw => h _ hw

theorem moved_within_iff (k : Int) {a b : Value α} : moved k a ⊑ b ↔ a ⊑ moved (-k) b := by
  constructor
  · intro h; have := moved_mono (-k) h; rwa [moved_cancel] at this
  · intro h; have := moved_mono k h; rwa [moved_cancel'] at this

theorem moved_shiftT {k : Int} {a : Value α} {w : Tuple α} : moved k a (shiftT k w) ↔ a w := by
  show a (shiftT (-k) (shiftT k w)) ↔ a w
  rw [shiftT_cancel]

theorem moved_single (k : Int) (w : Tuple α) : moved k (single w) = single (shiftT k w) := by
  ext v; constructor
  · intro (h : shiftT (-k) v = w); show v = _; rw [← h, shiftT_cancel']
  · intro (h : v = shiftT k w); show shiftT (-k) v = w; rw [h, shiftT_cancel]

theorem moved_tuple (k : Int) (a b : Value α) : moved k (a ⋅ b) = moved k a ⋅ moved k b := by
  ext w; constructor
  · rintro ⟨u, v, hu, hv, h⟩
    refine ⟨shiftT k u, shiftT k v, moved_shiftT.mpr hu, moved_shiftT.mpr hv, ?_⟩
    rw [← shiftT_append, ← h, shiftT_cancel']
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact ⟨_, _, hu, hv, shiftT_append _ _ _⟩

theorem moved_box (k : Int) (l : Option α) (a : Value α) :
    moved k (box l a) = box l (moved k a) := by
  ext w; constructor
  · rintro ⟨u, hu, h⟩
    refine ⟨shiftT k u, moved_shiftT.mpr hu, ?_⟩
    have := congrArg (shiftT k) h
    rw [shiftT_cancel'] at this
    rw [this]; simp [shiftT, Atom.shift]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, hu, by simp [shiftT, Atom.shift]⟩

/-! ## Folding with a function on values -/

mutual
  /-- One atom folded with `h`: a box is folded inside and then given to `h` [30.2]. -/
  def foldAtomW (h : Value α → Value α) : Atom α → Value α
    | .leaf x n => single [Atom.leaf x n]
    | .step β b => single [Atom.step β b]
    | .box l w => h (box l (foldTupleW h w))
  /-- One tuple folded with `h` [30.2]. -/
  def foldTupleW (h : Value α → Value α) : Tuple α → Value α
    | [] => unit
    | a :: w => foldAtomW h a ⋅ foldTupleW h w
end

/-- Every tuple of `a`, folded with `h` [30.2]. -/
def foldWith (h : Value α → Value α) (a : Value α) : Value α :=
  fun r => ∃ w, a w ∧ foldTupleW h w r

mutual
  theorem foldAtomW_app (F : Value α) : ∀ a : Atom α, foldAtomW (app F) a = foldAtom F a
    | .leaf _ _ => rfl
    | .step _ _ => rfl
    | .box l w => by simp [foldAtomW, foldAtom, foldTupleW_app F w]
  theorem foldTupleW_app (F : Value α) : ∀ w : Tuple α, foldTupleW (app F) w = foldTuple F w
    | [] => rfl
    | a :: w => by simp [foldTupleW, foldTuple, foldAtomW_app F a, foldTupleW_app F w]
end

/-- Folding with what a function value gives is the `fold` of the language [30.3]. -/
theorem foldWith_app (F a : Value α) : foldWith (app F) a = fold F a := by
  ext r; simp [foldWith, fold, foldTupleW_app]

mutual
  /-- `h` is given `x` while the atom is folded. -/
  def givenAtomW (h : Value α → Value α) : Atom α → Value α → Prop
    | .leaf _ _, _ => False
    | .step _ _, _ => False
    | .box l w, x => x = box l (foldTupleW h w) ∨ givenTupleW h w x
  /-- `h` is given `x` while the tuple is folded. -/
  def givenTupleW (h : Value α → Value α) : Tuple α → Value α → Prop
    | [], _ => False
    | a :: w, x => givenAtomW h a x ∨ givenTupleW h w x
end

/-- `x` is one of the pieces `h` is given while `a` is folded [30.2]. -/
def givenWith (h : Value α → Value α) (a x : Value α) : Prop := ∃ w, a w ∧ givenTupleW h w x

/-- Everything `h` is given while `a` is folded [30.2]. -/
def needsWith (h : Value α → Value α) (a : Value α) : Value α :=
  fun r => ∃ x, givenWith h a x ∧ x r

/-- `g'` gives more than `g`, and more for more. -/
def Above (g g' : Value α → Value α) : Prop := ∀ {x y : Value α}, x ⊑ y → g x ⊑ g' y

mutual
  theorem foldAtomW_mono {g g' : Value α → Value α} (hg : Above g g') :
      ∀ a : Atom α, foldAtomW g a ⊑ foldAtomW g' a
    | .leaf _ _ => within_refl _
    | .step _ _ => within_refl _
    | .box l w => hg (box_mono l (foldTupleW_mono hg w))
  theorem foldTupleW_mono {g g' : Value α → Value α} (hg : Above g g') :
      ∀ w : Tuple α, foldTupleW g w ⊑ foldTupleW g' w
    | [] => within_refl _
    | a :: w => tuple_mono (foldAtomW_mono hg a) (foldTupleW_mono hg w)
end

mutual
  theorem givenAtomW_mono {g g' : Value α → Value α} (hg : Above g g') :
      ∀ (a : Atom α) (x : Value α), givenAtomW g a x → ∃ x', givenAtomW g' a x' ∧ x ⊑ x'
    | .leaf _ _, _, h => h.elim
    | .step _ _, _, h => h.elim
    | .box l w, x, h => by
      rcases h with rfl | h
      · exact ⟨_, Or.inl rfl, box_mono l (foldTupleW_mono hg w)⟩
      · obtain ⟨x', hx', hle⟩ := givenTupleW_mono hg w x h
        exact ⟨x', Or.inr hx', hle⟩
  theorem givenTupleW_mono {g g' : Value α → Value α} (hg : Above g g') :
      ∀ (w : Tuple α) (x : Value α), givenTupleW g w x → ∃ x', givenTupleW g' w x' ∧ x ⊑ x'
    | [], _, h => h.elim
    | a :: w, x, h => by
      rcases h with h | h
      · obtain ⟨x', hx', hle⟩ := givenAtomW_mono hg a x h
        exact ⟨x', Or.inl hx', hle⟩
      · obtain ⟨x', hx', hle⟩ := givenTupleW_mono hg w x h
        exact ⟨x', Or.inr hx', hle⟩
end

mutual
  theorem foldAtomW_inhabited {g : Value α → Value α} : ∀ a : Atom α,
      (∀ x, givenAtomW g a x → Inhabited x → Inhabited (g x)) → Inhabited (foldAtomW g a)
    | .leaf _ _, _ => ⟨_, rfl⟩
    | .step _ _, _ => ⟨_, rfl⟩
    | .box l w, h => by
      obtain ⟨u, hu⟩ := foldTupleW_inhabited w fun x hx => h x (Or.inr hx)
      exact h _ (Or.inl rfl) ⟨[Atom.box l u], u, hu, rfl⟩
  theorem foldTupleW_inhabited {g : Value α → Value α} : ∀ w : Tuple α,
      (∀ x, givenTupleW g w x → Inhabited x → Inhabited (g x)) → Inhabited (foldTupleW g w)
    | [], _ => ⟨[], rfl⟩
    | a :: w, h => by
      obtain ⟨u, hu⟩ := foldAtomW_inhabited a fun x hx => h x (Or.inl hx)
      obtain ⟨v, hv⟩ := foldTupleW_inhabited w fun x hx => h x (Or.inr hx)
      exact ⟨u ++ v, u, v, hu, hv, rfl⟩
end

/-! ## Folding and moving levels -/

/-- `g` one works with after moving `k` levels: move back, apply, move. -/
def conj (k : Int) (g : Value α → Value α) : Value α → Value α :=
  fun x => moved k (g (moved (-k) x))

mutual
  theorem foldAtomW_shift (k : Int) (g : Value α → Value α) : ∀ a : Atom α,
      foldAtomW (conj k g) (a.shift k) = moved k (foldAtomW g a)
    | .leaf x n => by simp [foldAtomW, Atom.shift, moved_single, shiftT]
    | .step β b => by simp [foldAtomW, Atom.shift, moved_single, shiftT]
    | .box l w => by
      simp only [foldAtomW, Atom.shift]
      rw [foldTupleW_shift k g w]
      show moved k (g (moved (-k) (box l (moved k (foldTupleW g w))))) = _
      rw [moved_box, moved_cancel]
  theorem foldTupleW_shift (k : Int) (g : Value α → Value α) : ∀ w : Tuple α,
      foldTupleW (conj k g) (shiftT k w) = moved k (foldTupleW g w)
    | [] => by
      show unit = moved k unit
      exact (moved_single k []).symm
    | a :: w => by
      simp only [foldTupleW, shiftT]
      rw [foldAtomW_shift k g a, foldTupleW_shift k g w, moved_tuple]
end

theorem moved_eq_iff (k : Int) {x y : Value α} : x = moved k y ↔ moved (-k) x = y :=
  ⟨fun h => by rw [h, moved_cancel], fun h => by rw [← h, moved_cancel']⟩

mutual
  theorem givenAtomW_shift (k : Int) (g : Value α → Value α) : ∀ (a : Atom α) (x : Value α),
      givenAtomW (conj k g) (a.shift k) x ↔ givenAtomW g a (moved (-k) x)
    | .leaf _ _, _ => Iff.rfl
    | .step _ _, _ => Iff.rfl
    | .box l w, x => by
      simp only [givenAtomW, Atom.shift]
      rw [foldTupleW_shift k g w, ← moved_box, moved_eq_iff, givenTupleW_shift k g w x]
  theorem givenTupleW_shift (k : Int) (g : Value α → Value α) : ∀ (w : Tuple α) (x : Value α),
      givenTupleW (conj k g) (shiftT k w) x ↔ givenTupleW g w (moved (-k) x)
    | [], _ => Iff.rfl
    | a :: w, x => by
      simp only [givenTupleW, shiftT]
      rw [givenAtomW_shift k g a x, givenTupleW_shift k g w x]
end

theorem foldWith_moved (k : Int) (g : Value α → Value α) (d : Value α) :
    moved k (foldWith g d) = foldWith (conj k g) (moved k d) := by
  ext r; constructor
  · rintro ⟨w, hw, hr⟩
    refine ⟨shiftT k w, moved_shiftT.mpr hw, ?_⟩
    rw [foldTupleW_shift]; exact hr
  · rintro ⟨w, hw, hr⟩
    refine ⟨shiftT (-k) w, hw, ?_⟩
    have := foldTupleW_shift k g (shiftT (-k) w)
    rw [shiftT_cancel'] at this
    rw [this] at hr; exact hr

theorem givenWith_moved (k : Int) (g : Value α → Value α) (d x : Value α) :
    givenWith (conj k g) (moved k d) x ↔ givenWith g d (moved (-k) x) := by
  constructor
  · rintro ⟨w, hw, hx⟩
    refine ⟨shiftT (-k) w, hw, ?_⟩
    have := givenTupleW_shift k g (shiftT (-k) w) x
    rw [shiftT_cancel'] at this
    exact this.mp hx
  · rintro ⟨w, hw, hx⟩
    exact ⟨shiftT k w, moved_shiftT.mpr hw, (givenTupleW_shift k g w x).mpr hx⟩

theorem needsWith_moved (k : Int) (g : Value α → Value α) (d : Value α) :
    moved k (needsWith g d) = needsWith (conj k g) (moved k d) := by
  ext r; constructor
  · rintro ⟨x, hx, hr⟩
    refine ⟨moved k x, (givenWith_moved k g d _).mpr (by rw [moved_cancel]; exact hx), hr⟩
  · rintro ⟨x, hx, hr⟩
    refine ⟨moved (-k) x, (givenWith_moved k g d x).mp hx, ?_⟩
    show x (shiftT (- -k) (shiftT (-k) r))
    rw [shiftT_cancel]; exact hr

/-! ## A function closed under parts -/

/-- All that `h` gives for a part of `x` [30.3]. -/
def up (h : Value α → Value α) (x : Value α) : Value α := fun r => ∃ y, y ⊑ x ∧ h y r

theorem up_above {h h' : Value α → Value α} (hh : ∀ x, h x ⊑ h' x) : Above (up h) (up h') :=
  fun hxy _ ⟨z, hz, hr⟩ => ⟨z, within_trans hz hxy, hh z _ hr⟩

theorem within_up (h : Value α → Value α) (x : Value α) : h x ⊑ up h x :=
  fun _ hr => ⟨x, within_refl x, hr⟩

/-- A function that gives more for more is closed already [30.3]. -/
theorem up_of_mono {h : Value α → Value α} (hh : ∀ {x y : Value α}, x ⊑ y → h x ⊑ h y) :
    up h = h := by
  funext x
  exact within_antisymm (fun r ⟨y, hy, hr⟩ => hh hy r hr) (within_up h x)

/-- So folding with the closure of what a function value gives is the `fold` of the language
[30.3]. -/
theorem foldWith_up_app (F a : Value α) : foldWith (up (app F)) a = fold F a := by
  rw [up_of_mono (fun hxy => app_mono (within_refl F) hxy), foldWith_app]

theorem up_conj (k : Int) (h : Value α → Value α) : up (conj k h) = conj k (up h) := by
  funext x; ext r; constructor
  · rintro ⟨y, hy, hr⟩
    exact ⟨moved (-k) y, moved_mono (-k) hy, hr⟩
  · rintro ⟨z, hz, hr⟩
    refine ⟨moved k z, (moved_within_iff k).mpr hz, ?_⟩
    show h (moved (-k) (moved k z)) (shiftT (-k) r)
    rw [moved_cancel]; exact hr

/-! ## The laws -/

theorem lfp_within_lfp {f g : Value α → Value α} (h : ∀ x, f x ⊑ g x) : lfp f ⊑ lfp g :=
  fun _ hw T hT => hw T (within_trans (h T) hT)

theorem inhabited_of_ne {a : Value α} (h : a ≠ nothing) : Inhabited a :=
  Classical.byContradiction fun hn => h (by
    ext w; exact ⟨fun hw => hn ⟨w, hw⟩, fun hw => hw.elim⟩)

theorem ne_of_inhabited {a : Value α} (h : Inhabited a) : a ≠ nothing := by
  rintro rfl; obtain ⟨_, hw⟩ := h; exact hw

/-- The sets of tuples are data: they keep every law the evaluator asks of data [30.4]. -/
instance setsAreData : Evaluator.Data (Value α) where
  le := within
  bot := nothing
  inf := meet
  sup := sum
  sh := moved
  le_refl := within_refl
  le_trans := within_trans
  le_antisymm := within_antisymm
  bot_le := nothing_within
  inf_le_left := meet_within_left
  inf_le_right := meet_within_right
  le_inf := fun h₁ h₂ => within_meet.mpr ⟨h₁, h₂⟩
  le_sup_left := within_sum_left
  le_sup_right := within_sum_right
  sup_le := fun h₁ h₂ => sum_within.mpr ⟨h₁, h₂⟩
  inf_sup_le := fun a b c => by rw [meet_sum]; exact within_refl _
  sh_zero := moved_zero
  sh_add := fun j k d => moved_moved j k d
  sh_mono := fun k _ _ h => moved_mono k h
  lfp := lfp
  lfp_mono := lfp_within_lfp
  lfp_le := lfp_induction
  lfp_fix := fun hf => (lfp_eq hf).symm
  foldD := fun h d => foldWith (up h) d
  foldNeeds := fun h d => needsWith (up h) d
  foldD_mono := fun hh hd r ⟨w, hw, hr⟩ =>
    ⟨w, hd w hw, foldTupleW_mono (up_above hh) w r hr⟩
  foldNeeds_mono := fun hh hd r ⟨x, ⟨w, hw, hx⟩, hr⟩ => by
    obtain ⟨x', hx', hle⟩ := givenTupleW_mono (up_above hh) w x hx
    exact ⟨x', ⟨w, hd w hw, hx'⟩, hle r hr⟩
  sh_foldD := fun k h d => by
    show moved k (foldWith (up h) d) = foldWith (up (conj k h)) (moved k d)
    rw [up_conj, foldWith_moved]
  sh_foldNeeds := fun k h d => by
    show moved k (needsWith (up h) d) = needsWith (up (conj k h)) (moved k d)
    rw [up_conj, needsWith_moved]
  foldGiven := fun h d x => givenWith (up h) d x
  foldGiven_le := fun hx r hr => ⟨_, hx, hr⟩
  foldGiven_mono := fun hh hd ⟨w, hw, hx⟩ => by
    obtain ⟨x', hx', hle⟩ := givenTupleW_mono (up_above hh) w _ hx
    exact ⟨x', ⟨w, hd w hw, hx'⟩, hle⟩
  foldD_some := fun {h d} hd hg => by
    obtain ⟨w, hw⟩ := inhabited_of_ne hd
    obtain ⟨r, hr⟩ := foldTupleW_inhabited (g := up h) w fun x hx hi => by
      obtain ⟨r, hr⟩ := inhabited_of_ne (hg x ⟨w, hw, hx⟩ (ne_of_inhabited hi))
      exact ⟨r, within_up h x r hr⟩
    exact ne_of_inhabited ⟨r, w, hw, hr⟩
  sh_foldGiven := fun k h d x => by
    show givenWith (up (conj k h)) (moved k d) x ↔ givenWith (up h) d (moved (-k) x)
    rw [up_conj, givenWith_moved]

/-! ## The operations -/

/-- `,` is an operation on data, and gives something for something [30.5]. -/
def tupleOp : Evaluator.Op (Value α) where
  run := tuple
  mono := tuple_mono

/-- `&` is an operation on data [30.5]. -/
def meetOp : Evaluator.Op (Value α) where
  run := meet
  mono := meet_mono

/-- `|` is an operation on data, and gives something for something [30.5]. -/
def sumOp : Evaluator.Op (Value α) where
  run := sum
  mono := sum_mono

/-- A box, with or without a label, is an operation on data: it boxes its first argument, and
gives something for something [30.5]. -/
def boxOp (l : Option α) : Evaluator.Op (Value α) where
  run := fun a _ => box l a
  mono := fun h _ => box_mono l h

/-- `,` of something and something is something [30.5]. -/
theorem tupleOp_total : (tupleOp : Evaluator.Op (Value α)).total := fun a b ha hb => by
  obtain ⟨u, hu⟩ := inhabited_of_ne ha
  obtain ⟨v, hv⟩ := inhabited_of_ne hb
  exact ne_of_inhabited ⟨u ++ v, u, v, hu, hv, rfl⟩

/-- [30.5] -/
theorem sumOp_total : (sumOp : Evaluator.Op (Value α)).total := fun a _ ha _ => by
  obtain ⟨u, hu⟩ := inhabited_of_ne ha
  exact ne_of_inhabited ⟨u, Or.inl hu⟩

/-- [30.5] -/
theorem boxOp_total (l : Option α) : (boxOp l : Evaluator.Op (Value α)).total :=
  fun a _ ha _ => by
    obtain ⟨u, hu⟩ := inhabited_of_ne ha
    exact ne_of_inhabited ⟨[Atom.box l u], u, hu, rfl⟩

end Nagelfluh
