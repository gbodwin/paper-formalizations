import OnlineReachabilityPreservers.HalfSixAlignedVertexSlice
import OnlineReachabilityPreservers.HalfSixRowRankCompression
import OnlineReachabilityPreservers.HalfSixShiftPhaseBudget
import OnlineReachabilityPreservers.HalfSixTwoAxisPhases

/-! Fit the original vertex and path budgets on a large subfamily. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- At phase zero the occupied path block count pays one startup
block per supported row and at most its length in additional width. -/
theorem shiftedHalfSix_zero_phase_width_charge {n r L : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (positive : 0 < L) :
    L * occupiedShiftedHalfSixBlockCount rows L (fun _ => 0) ≤
      L * (univ.filter fun i => rows i ≠ []).card + ∑ i, (rows i).length := by
  let zero (_ : Fin r) : Fin L := ⟨0,positive⟩
  change L * occupiedShiftedHalfSixBlockCount rows L (fun i => (zero i).val) ≤ _
  rw [occupiedShiftedHalfSixBlockCount_eq_sum rows simple positive zero,mul_sum,card_filter]
  simp_rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases empty : rows i = []
  · simp [empty]
  · simp only [ite_eq_right empty,ite_eq_left empty,zero,Nat.add_zero,Nat.mul_add,Nat.mul_one]
    have count := Nat.div_mul_le_self ((rows i).length-1) L
    rw [Nat.mul_comm] at count
    omega

/-- With at most a third of the original rows, phase zero fits the
path budget whenever the width times that budget is at least three
times the retained mass. -/
theorem shiftedHalfSix_zero_phase_fits_sparse_row_support {n p r L : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (positive : 0 < L)
    (support : 3*(univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3*(∑ i, (rows i).length) ≤ L*p) :
    occupiedShiftedHalfSixBlockCount rows L (fun _ => 0) ≤ p := by
  apply Nat.le_of_mul_le_mul_left _ positive
  have cost := shiftedHalfSix_zero_phase_width_charge rows simple positive
  have scaled := Nat.mul_le_mul_left L support
  nlinarith only [cost,scaled,mass]

private theorem fourfold_width_budget {b M : ℕ} (positive : 0 < b) (dense : b ≤ M) :
    0 < 4*M/b ∧ 3*M ≤ b*(4*M/b) := by
  have split := Nat.mod_add_div (4*M) b
  have rem := Nat.mod_lt (4*M) positive
  exact ⟨Nat.div_pos (by omega) positive,by omega⟩

/-- Erasing incidences only decreases the number of nonempty pieces. -/
theorem maskedShiftedHalfSixOccupied_card_le_raw {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → ℕ) (original : Finset (Fin r × Fin n)) :
    (maskedShiftedHalfSixOccupied rows (L := L) offset original).card ≤ occupiedShiftedHalfSixBlockCount rows L offset := by
  apply card_le_card
  intro j on
  have nonempty := (mem_filter.mp on).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro empty
  exact nonempty (List.sublist_nil.mp (empty ▸ maskedShiftedHalfSixBlocks_sublist rows offset original j))

/-- An unmasked phase inside the path budget still fits after any
incidence mask. -/
theorem halfSix_mem_survivingPhaseAssignments_of_raw_fit {n p r L : ℕ}
    (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L)
    (fit : occupiedShiftedHalfSixBlockCount rows L (fun j => (offset j).val) ≤ p) :
    offset ∈ halfSixSurvivingPhaseAssignments rows L p :=
  mem_filter.mpr ⟨mem_univ _,(maskedShiftedHalfSixOccupied_card_le_raw rows
    (fun j => (offset j).val) (halfSixJointPhaseMask rows offset)).trans fit⟩

/-- Select a third of the arrivals and a third of the original labels
by incidence mass. Under the local rank-interval condition, the copied
rows retain at least one twenty-fifth of the mass. The zero row phase
fits the original path budget before erasure. -/
theorem exists_aligned_half_six_rectangle_with_raw_budgets {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (nLarge : 3 ≤ n) (pLarge : 3 ≤ p) (denseV : n ≤ ∑ i, (paths i).length) (denseR : p ≤ ∑ i, (paths i).length)
    (charge : ∀ v, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1)) <
      4*(∑ i, (paths i).length)/n) :
    let M := ∑ i, (paths i).length
    let D := 4*M/n
    let L := 4*M/p
    ∃ arrivals : Finset (Fin p), ∃ vertices : Finset (Fin n), ∃ shift : Fin n → Fin D,
      let restricted := keepVertexSetInRows (keepArrivalRows paths arrivals) vertices
      let copied := shiftedListVertexPaths restricted D (fun v => (shift v).val)
      let rows := indexListPathsOnOccupied copied
      arrivals.card = p/3 ∧
      (univ.biUnion fun i => (copied i).toFinset).card ≤ n ∧
      M ≤ 25*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length) ≤ M ∧
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (∀ x, (occurrences (fun i => (rows i).toFinset) x).card ≤ D) ∧
      occupiedShiftedHalfSixBlockCount rows L (fun _ => 0) ≤ p ∧
      (halfSixSurvivingPhaseAssignments rows L p).Nonempty := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  have ⟨Dpos,Dwide⟩ := fourfold_width_budget (by omega : 0 < n) denseV
  have ⟨Lpos,Lwide⟩ := fourfold_width_budget (by omega : 0 < p) denseR
  obtain ⟨arrivals,arrivalCount,share⟩ := exists_third_weighted_support (fun i => (paths i).length)
    (by simpa only [Fintype.card_fin] using pLarge)
  simp only [Fintype.card_fin] at arrivalCount
  let selected := keepArrivalRows paths arrivals
  have sub (i) : (selected i).Sublist (paths i) := by
    by_cases hit : i ∈ arrivals <;> simp [selected,keepArrivalRows,hit]
  have selectedSimple (i) := (sub i).nodup (simple i)
  have selectedMass : (∑ i, (selected i).length) = ∑ i ∈ arrivals, (paths i).length := calc
    _ = ∑ i, if i ∈ arrivals then (paths i).length else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hit : i ∈ arrivals <;> simp [selected,keepArrivalRows,hit]
    _ = _ := by rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  have selectedUpper : (∑ i, (selected i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
  have selectedWide : 3*(∑ i, (selected i).length) ≤ n*D :=
    (Nat.mul_le_mul_left 3 selectedUpper).trans Dwide
  have selectedHalf : HalfBridgeFree (Before selected) 6 := by
    intro k hk b early
    exact half hk (b.mapPaths id Function.injective_id fun i _ _ step =>
      listBefore_of_sublist (simple i) (sub i) step) early
  have selectedCharge (v : Fin n) : (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals selected v, (ranks.2-ranks.1)) < D :=
    (halfSixAlignmentTerminalRankCharge_sublist_le simple sub v).trans_lt (charge v)
  obtain ⟨vertices,shift,vertexFit,retains,within,copiedSimple,copiedHalf,copiedDegree⟩ :=
    exists_bounded_aligned_half_six_vertex_slice_at_width selected selectedSimple selectedHalf nLarge Dpos selectedWide selectedCharge
  let restricted := keepVertexSetInRows selected vertices
  let copied := shiftedListVertexPaths restricted D (fun v => (shift v).val)
  let rows := indexListPathsOnOccupied copied
  obtain ⟨valid,safe,degree⟩ := indexListPathsOnOccupied_halfFree_spec copied copiedSimple copiedHalf copiedDegree
  have indexedMass : (∑ i, (rows i).length) = ∑ i, (copied i).length := sum_congr rfl fun i _ => (valid i).2
  have massLower : M ≤ 25*(∑ i, (rows i).length) := by
    rw [indexedMass]
    have first : M ≤ 5*(∑ i, (selected i).length) := by rw [selectedMass]; exact share
    exact first.trans ((Nat.mul_le_mul_left 5 retains).trans_eq (by ring))
  have massUpper : (∑ i, (rows i).length) ≤ M := by rw [indexedMass]; exact within.trans selectedUpper
  have occupied : (univ.filter fun i => rows i ≠ []).card ≤ arrivals.card := by
    apply card_le_card
    intro i on
    by_contra missing
    have erased : selected i = [] := by simp [selected,keepArrivalRows,missing]
    have count := (valid i).2
    have absent : rows i = [] := List.length_eq_zero_iff.mp (by
      rw [count]
      simp [copied, restricted, shiftedListVertexPaths, keepVertexSetInRows, erased])
    exact (mem_filter.mp on).2 absent
  have support : 3*(univ.filter fun i => rows i ≠ []).card ≤ p := by
    rw [arrivalCount] at occupied
    omega
  change 3*M ≤ p*L at Lwide
  rw [Nat.mul_comm p L] at Lwide
  have raw := shiftedHalfSix_zero_phase_fits_sparse_row_support rows (fun i => (valid i).1) Lpos support
    ((Nat.mul_le_mul_left 3 massUpper).trans Lwide)
  let zero (_ : Fin p) : Fin L := ⟨0,Lpos⟩
  exact ⟨arrivals,vertices,shift,arrivalCount,vertexFit,massLower,massUpper,
    fun i => (valid i).1,safe,degree,raw,zero,halfSix_mem_survivingPhaseAssignments_of_raw_fit rows zero raw⟩

end OnlineReachabilityPreservers
