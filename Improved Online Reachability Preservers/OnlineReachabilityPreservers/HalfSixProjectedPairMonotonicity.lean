import OnlineReachabilityPreservers.HalfSixRowColumnPairs
import OnlineReachabilityPreservers.HalfSixShortTriangleOutput

/-! The projected pair graph is monotone under taking subrows. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- An interval-pair witness on subrows is also a witness on the original
rows. On simple rows, every retained comparison has its original orientation. -/
theorem halfSixRowColumnPairs_subset_of_sublist {n p : ℕ}
    {paths kept : Fin p → List (Fin n)}
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ i, (kept i).Sublist (paths i)) :
    halfSixRowColumnPairs kept ⊆ halfSixRowColumnPairs paths := by
  classical
  have lift {i x y} (step : Before kept i x y) : Before paths i x y :=
    listBefore_of_sublist (simple i) (sub i) step
  let bridge (b : Bridge (Before kept) 1) : Bridge (Before paths) 1 :=
    b.mapPaths id Function.injective_id (fun _ _ _ step => lift step)
  let cycle (c : DirectedRowTriangle kept) : DirectedRowTriangle paths :=
    ⟨c.row, c.distinctRows, c.vertex, fun i => lift (c.step i)⟩
  intro pair member
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rcases (mem_filter.mp member).2 with ⟨v, pattern, backward, rfl⟩ |
    ⟨b, c, j, i, row, first, last, rfl⟩ | ⟨b, c, j, row, first, middle, last, rfl⟩
  · let old : HalfSixTerminalPattern paths v :=
      { pattern with triangle := bridge pattern.triangle
                     outStep := lift pattern.outStep
                     middleStep := lift pattern.middleStep
                     inStep := lift pattern.inStep }
    exact Or.inl ⟨v, old, backward, rfl⟩
  · exact Or.inr (Or.inl ⟨bridge b, cycle c, j, i, row, lift first, lift last, rfl⟩)
  · exact Or.inr (Or.inr ⟨bridge b, cycle c, j, row, lift first, lift middle, lift last, rfl⟩)

/-- Recomputing projected pairs after an erasure only keeps edges of the
original graph with both endpoints still occupied. -/
theorem halfSixRowColumnPairs_erase_subset_induced {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (mask : Finset (Fin p × Fin n)) :
    halfSixRowColumnPairs (erasePieceIncidences paths mask) ⊆
      (halfSixRowColumnPairs paths).filter (fun pair => Disjoint pair mask) := by
  classical
  intro pair member
  refine mem_filter.mpr ⟨halfSixRowColumnPairs_subset_of_sublist simple
    (erasePieceIncidences_sublist paths mask) member, disjoint_left.mpr ?_⟩
  rintro ⟨i,x⟩ inPair erased
  have occupied := (mem_pieceIncidences.mp (halfSixRowColumnPairs_supported member inPair)).2
  exact (mem_erasePieceIncidences.mp occupied).2 erased

/-- With no occupied projected pairs, the original interval split test holds.
Conversely any projected pair certifies a failed part of that test. -/
theorem halfSixRowColumnPairs_eq_empty_iff {n p : ℕ} (paths : Fin p → List (Fin n)) :
    halfSixRowColumnPairs paths = ∅ ↔ HalfSixIntervalTrianglesSafe paths := by
  classical
  constructor
  · intro empty
    have impossible {pair} (witness : IsHalfSixRowColumnPair paths pair) : False := by
      have member : pair ∈ halfSixRowColumnPairs paths := mem_filter.mpr ⟨mem_univ _, witness⟩
      rw [empty] at member
      exact notMem_empty _ member
    constructor
    · intro vertex pattern
      by_contra! backward
      exact impossible (Or.inl ⟨vertex, pattern, backward, rfl⟩)
    · intro b c j interval
      rcases interval with ⟨i, row, first, last⟩ | ⟨row, first, middle, last⟩
      · exact impossible (Or.inr (Or.inl ⟨b, c, j, i, row, first, last, rfl⟩))
      · exact impossible (Or.inr (Or.inr ⟨b, c, j, row, first, middle, last, rfl⟩))
  · intro safe
    apply eq_empty_iff_forall_notMem.mpr
    intro pair member
    rcases (mem_filter.mp member).2 with ⟨v, pattern, backward, _⟩ |
      ⟨b, c, j, i, row, first, last, _⟩ | ⟨b, c, j, row, first, middle, last, _⟩
    · exact (not_lt_of_ge (safe.1 v pattern)) backward
    · exact safe.2 b c j (Or.inl ⟨i, row, first, last⟩)
    · exact safe.2 b c j (Or.inr ⟨row, first, middle, last⟩)

/-- An erasure is an interval cover exactly when its recomputed pair graph is empty. -/
theorem halfSixIntervalTriangleIncidenceCover_iff_no_residual_row_column_pairs {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (mask : Finset (Fin p × Fin n)) :
    HalfSixIntervalTriangleIncidenceCover paths mask ↔
      halfSixRowColumnPairs (erasePieceIncidences paths mask) = ∅ :=
  (halfSixIntervalTriangleIncidenceCover_iff_erase paths simple mask).trans
    (halfSixRowColumnPairs_eq_empty_iff _).symm

namespace SourceAudit

set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 6000000 in
/-- Erasing a bridge comparison away from the projected endpoints can give
strictly fewer edges than taking the induced graph on surviving cells. -/
theorem prefixIntervalExample_residual_pairs_strict :
    (∀ cutoff, HalfBridgeFree (Before prefixIntervalExample) cutoff) ∧
    ({(2, 1), (2, 2)} : Finset (Fin 5 × Fin 10)) ∈ halfSixRowColumnPairs prefixIntervalExample ∧
    Disjoint ({(2, 1), (2, 2)} : Finset (Fin 5 × Fin 10)) {(1, 4)} ∧
    halfSixRowColumnPairs (erasePieceIncidences prefixIntervalExample {(1, 4)}) = ∅ := by
  classical
  refine ⟨prefixIntervalExample_halfFree, ?_, by decide, ?_⟩
  · apply mem_filter.mpr
    refine ⟨mem_univ _, Or.inr (Or.inl ?_)⟩
    have first : Before prefixIntervalExample 2 0 2 := by unfold BeforeIn; decide
    have second : Before prefixIntervalExample 1 2 4 := by unfold BeforeIn; decide
    have river : Before prefixIntervalExample 0 0 4 := by unfold BeforeIn; decide
    let bridge := threeListBridge (by decide) (by decide) (by decide) first second river
    let cycle : DirectedRowTriangle prefixIntervalExample := DirectedRowTriangle.ofSteps
      (a := 2) (b := 3) (c := 4) (x := 1) (y := 3) (z := 5) (by decide) (by decide) (by decide)
      (by unfold BeforeIn; decide) (by unfold BeforeIn; decide) (by unfold BeforeIn; decide)
    refine ⟨bridge, cycle, 0, 0, rfl, ?_, ?_, rfl⟩
    · change Before prefixIntervalExample 2 1 0
      unfold BeforeIn
      decide
    · change Before prefixIntervalExample 2 2 3
      unfold BeforeIn
      decide
  · let residual : Fin 5 → List (Fin 10) := ![[0, 4, 6], [2, 7], [1, 0, 2, 3], [3, 5, 8], [5, 1, 9]]
    have erased : erasePieceIncidences prefixIntervalExample {(1, 4)} = residual := by
      funext i
      fin_cases i <;> simp [residual, erasePieceIncidences, prefixIntervalExample]
    rw [erased]
    have noDetour : ∀ (r : Fin 5) (x z : Fin 10), Before residual r x z →
        (∀ (a : Fin 5) (y : Fin 10), a ≠ r → ¬ Before residual a x y) ∨
        (∀ (b : Fin 5) (y : Fin 10), b ≠ r → ¬ Before residual b y z) := by
      dsimp only [residual]
      unfold BeforeIn
      decide +kernel
    have noBridge (b : Bridge (Before residual) 1) : False := by
      rcases noDetour b.river (b.vertex 0) (b.vertex 2) b.riverStep with noStart | noEnd
      · exact noStart (b.arc 0) (b.vertex 1) (b.river_ne_arc 0).symm (b.arcStep 0)
      · exact noEnd (b.arc 1) (b.vertex 1) (b.river_ne_arc 1).symm (b.arcStep 1)
    exact (halfSixRowColumnPairs_eq_empty_iff residual).mpr
      ⟨fun _ pattern => (noBridge pattern.triangle).elim, fun b _ _ => (noBridge b).elim⟩

end SourceAudit

end OnlineReachabilityPreservers
