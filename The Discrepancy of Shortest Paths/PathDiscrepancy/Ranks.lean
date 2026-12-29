import PathDiscrepancy.Cuts
import PathDiscrepancy.Energy

/-! Claim 6.6. Rank the finite set of vertical cuts by horizontal coordinate.
Use the same rank and the same positive width on every edge in a strip. -/
namespace PathDiscrepancy.Grid
open Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

abbrev Site (C : Finset R) := C × R

def rank (C : Finset R) (x : R) : ℕ := (C.filter fun z => z < x).card

def level {C : Finset R} (p : Site C) := rank C p.1.val

variable {C : Finset R} {x y : R}

omit [Field R] [IsStrictOrderedRing R] in
theorem rank_strict (hx : x ∈ C) (lt : x < y) : rank C x < rank C y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨m,h⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,h.trans lt⟩
  · intro h
    exact (lt_irrefl x) (mem_filter.mp (h (mem_filter.mpr ⟨hx,lt⟩))).2

omit [Field R] [IsStrictOrderedRing R] in
theorem rank_inj (hx : x ∈ C) (hy : y ∈ C) (eq : rank C x = rank C y) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact ((rank_strict hx h).ne eq).elim
  · exact h
  · exact ((rank_strict hy h).ne eq.symm).elim

omit [Field R] [IsStrictOrderedRing R] in
theorem rank_next (hx : x ∈ C) (lt : x < y)
    (gap : ∀ z ∈ C, x < z → z < y → False) : rank C y = rank C x + 1 := by
  have eq : C.filter (fun z => z < y) = insert x (C.filter (fun z => z < x)) := by
    ext z
    simp only [mem_filter,mem_insert]
    constructor
    · rintro ⟨hz,zy⟩
      rcases lt_trichotomy z x with h|h|h
      · exact .inr ⟨hz,h⟩
      · exact .inl h
      · exact (gap z hz h zy).elim
    · rintro (rfl|⟨hz,zx⟩)
      · exact ⟨hx,lt⟩
      · exact ⟨hz,zx.trans lt⟩
  unfold rank
  rw [eq,card_insert_of_notMem (by simp)]

noncomputable def coord (C : Finset R) (i : ℕ) : R := by
  classical
  exact if h : ∃ x ∈ C, rank C x = i then h.choose else 0

omit [IsStrictOrderedRing R] in
theorem coord_rank (hx : x ∈ C) : coord C (rank C x) = x := by
  classical
  have h : ∃ u ∈ C, rank C u = rank C x := ⟨x,hx,rfl⟩
  unfold coord
  simp only [h,↓reduceDIte]
  exact rank_inj h.choose_spec.1 hx h.choose_spec.2

noncomputable def width (C : Finset R) (i : ℕ) := coord C (i+1) - coord C i

omit [IsStrictOrderedRing R] in
theorem width_eq {u v : Site C} (h : level v = level u + 1) :
    width C (level u) = v.1.val - u.1.val := by
  rw [width,← h,level,level,coord_rank v.1.property,coord_rank u.1.property]

omit [Field R] [IsStrictOrderedRing R] in
theorem level_inj {u v : Site C} (h : level u = level v) : u.1 = v.1 :=
  Subtype.ext (rank_inj u.1.property v.1.property h)

omit [Field R] [IsStrictOrderedRing R] in
theorem level_lt {u v : Site C} (h : level u < level v) : u.1.val < v.1.val := by
  rcases lt_trichotomy u.1.val v.1.val with lt|eq|gt
  · exact lt
  · exact (h.ne (congrArg (rank C) eq)).elim
  exact (lt_asymm h (rank_strict v.1.property gt)).elim

end PathDiscrepancy.Grid
