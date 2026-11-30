import DirectedFlowCutGap.RationalFourierMotzkin

/-! Restrict a finite system of rational inequalities to a specified list
of coordinates, filling the other coordinates with zero. -/
namespace DirectedFlowCutGap.RationalCoordinateProjection

open scoped BigOperators
open RationalFourierMotzkin

structure Coordinates (n : ℕ) where
  keys : List (Fin n)
  distinct : keys.Nodup

abbrev Coordinates.size {n : ℕ} (C : Coordinates n) : ℕ := C.keys.length

def Coordinates.index {n : ℕ} (C : Coordinates n) (i : Fin C.size) : Fin n := C.keys[i.val]

private theorem index_injective {n : ℕ} (C : Coordinates n) : Function.Injective C.index := by
  intro a b equal
  exact Fin.ext (C.distinct.getElem_inj.mp equal)

theorem index_member {n : ℕ} (C : Coordinates n) (i : Fin C.size) :
    C.index i ∈ C.keys :=
  List.getElem_mem i.isLt

def restrict {n : ℕ} {K : Type*} (C : Coordinates n) (x : Fin n → K) : Fin C.size → K :=
  fun i => x (C.index i)

def expand {n : ℕ} {K : Type*} [Zero K] (C : Coordinates n) (x : Fin C.size → K) (i : Fin n) : K :=
  if member : i ∈ C.keys then x ⟨C.keys.idxOf i, List.idxOf_lt_length_iff.mpr member⟩ else 0

@[simp] theorem expand_at_index {n : ℕ} {K : Type*} [Zero K] (C : Coordinates n)
    (x : Fin C.size → K) (slot : Fin C.size) : expand C x (C.index slot) = x slot := by
  rw [expand, dite_eq_left (index_member C slot)]
  congr 1
  apply index_injective C
  exact List.getElem_idxOf _

theorem expand_restrict {n : ℕ} {K : Type*} [Zero K] (C : Coordinates n)
    (x : Fin n → K) (i : Fin n) (member : i ∈ C.keys) :
    expand C (restrict C x) i = x i := by
  rw [expand, dite_eq_left member]
  exact congrArg x (List.getElem_idxOf _)

theorem expand_zero {n : ℕ} {K : Type*} [Zero K] (C : Coordinates n)
    (x : Fin C.size → K) (i : Fin n) (absent : i ∉ C.keys) :
    expand C x i = 0 := dite_eq_right absent

theorem sum_expand {n : ℕ} {K : Type*} [Field K] (C : Coordinates n)
    (coeff : Fin n → K) (x : Fin C.size → K) :
    (∑ i, coeff i*expand C x i) = ∑ j, coeff (C.index j)*x j := by
  classical
  let injection : Fin C.size ↪ Fin n := ⟨C.index,index_injective C⟩
  let support := (Finset.univ : Finset (Fin C.size)).map injection
  have member (i : Fin n) (found : i ∈ C.keys) : i ∈ support := by
    obtain ⟨k, valid, eq⟩ := List.mem_iff_getElem.mp found
    exact Finset.mem_map.mpr ⟨⟨k, valid⟩, Finset.mem_univ _, eq⟩
  calc
    _ = ∑ i ∈ support, coeff i*expand C x i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ support)
      intro i _ absent
      rw [expand_zero C x i (fun inKeys => absent (member i inKeys)),mul_zero]
    _ = _ := by
      rw [Finset.sum_map]
      simp only [injection, Function.Embedding.coeFn_mk, expand_at_index]

private def restrictRow {n : ℕ} (C : Coordinates n) (r : Row n) : Row C.size :=
  ⟨restrict C r.coeff, r.constant⟩

private theorem restrictRow_eval {n : ℕ} {K : Type*} [Field K] (C : Coordinates n) (r : Row n)
    (x : Fin C.size → K) : (restrictRow C r).eval x = r.eval (expand C x) := by
  simp only [Row.eval, restrictRow, restrict, sum_expand]

private def relevant {d : ℕ} (r : Row d) : Bool :=
  decide (r.constant < 0) || (List.finRange d).any fun i => decide (r.coeff i ≠ 0)

private theorem discarded {d : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r : Row d) (absent : relevant r = false) (x : Fin d → K) : 0 ≤ r.eval x := by
  have checks : ¬r.constant < 0 ∧ ∀ i, r.coeff i = 0 := by
    simpa only [relevant, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_false,
      List.mem_finRange, true_implies, not_not] using absent
  simp only [Row.eval, checks.2, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  exact Rat.cast_nonneg.mpr (le_of_not_gt checks.1)

/-- Drop rows that became a nonnegative constant after projection. -/
def project {n : ℕ} (C : Coordinates n) (rows : List (Row n)) : List (Row C.size) :=
  (rows.map (restrictRow C)).filter relevant

theorem project_satisfies {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (C : Coordinates n) (rows : List (Row n)) (x : Fin C.size → K) :
    Satisfies (project C rows) x ↔ Satisfies rows (expand C x) := by
  constructor
  · intro holds r member
    rw [← restrictRow_eval]
    cases keep : relevant (restrictRow C r)
    · exact discarded _ keep x
    · exact holds _ (List.mem_filter.mpr ⟨List.mem_map_of_mem member,keep⟩)
  · intro holds r member
    obtain ⟨prior, found, rfl⟩ := List.mem_map.mp (List.mem_filter.mp member).1
    rw [restrictRow_eval]
    exact holds _ found

end DirectedFlowCutGap.RationalCoordinateProjection
