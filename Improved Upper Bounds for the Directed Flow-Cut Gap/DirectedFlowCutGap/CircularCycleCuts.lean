import DirectedFlowCutGap.CircularCoverRounding
import DirectedFlowCutGap.CycleIntervalDemand

/-! Rounded cyclic prefixes give finite families of directed cycle cuts. -/
namespace DirectedFlowCutGap.CircularCycleCuts

open scoped BigOperators NNReal ENNReal
open CircularCoverRounding
open UniformCycleEdgeFactor (cycle arc indexedArc graphEdges_cycle vertex_eq)

private abbrev Edge (n : ℕ) := Fin n × Fin n

private theorem period_mod {n D k : ℕ} (p : Prefix n D k) (positive : 0 < D) [NeZero n]
    (shift i : ℕ) : coordinate p shift (i%n) = coordinate p shift i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i < n
    · rw [Nat.mod_eq_of_lt small]
    · have jlt : i-n < i := by have := NeZero.pos n; omega
      have full : i-n+n = i := Nat.sub_add_cancel (le_of_not_gt small)
      have same := coordinate_period p positive shift (i-n)
      rw [full] at same
      have residue : i%n = (i-n)%n := by
        conv_lhs => rw [← full, Nat.add_mod_right]
      rw [residue,ih _ jlt,← same]

def cut {n D k : ℕ} [NeZero n] (p : Prefix n D k) (shift : ℕ) : Finset (Edge n) :=
  (Finset.univ.filter fun i : Fin n => coordinate p shift i.val = 1).map (indexedArc n)

theorem cut_actual {n D k : ℕ} [NeZero n] (p : Prefix n D k) (shift : ℕ) :
    cut p shift ⊆ graphEdges (cycle n) := by
  rw [cut,graphEdges_cycle]
  exact Finset.map_subset_map.mpr (Finset.filter_subset ..)

theorem mem_cut {n D k : ℕ} [NeZero n] (p : Prefix n D k) (shift : ℕ) (i : Fin n) :
    arc i ∈ cut p shift ↔ coordinate p shift i.val = 1 := by
  change indexedArc n i ∈ _ ↔ _
  rw [cut,Finset.mem_map' (indexedArc n)]
  simp

theorem cut_valid {n D k : ℕ} [NeZero n] (p : Prefix n D k) (positive : 0 < D) (shift : ℕ)
    (w : Edge n → ℝ≥0) (covers : ∀ (s : Fin n) (length : ℕ) (short : length < n),
      1 ≤ (PeriodicCycleEdgeFactor.demandPath short s).edgeWeight w →
        p.mass s.val + D ≤ p.mass (s.val+length)) :
    IsIntegralEdgeCut (cycle n) (cut p shift) (edgeThresholdDemands (cycle n) w) := by
  intro s t demand path
  have short : path.edgeLength < n := path.edgeLength_lt_card.trans_eq (Fintype.card_fin n)
  have target := vertex_eq path path.edgeLength le_rfl
  change path.vertex (Fin.last path.edgeLength) = _ at target
  rw [path.target_eq] at target
  have mass : 1 ≤ (PeriodicCycleEdgeFactor.demandPath short s).edgeWeight w := by
    exact (coe_le_edgeDistance_iff _ _ _ _ 1).mp
      (show (1 : ℝ≥0∞) ≤ edgeDistance (cycle n) w s (s+Fin.ofNat n path.edgeLength) from target ▸ demand) _
  have hit := interval_count_positive p positive shift s.val path.edgeLength (covers s _ short mass)
  have selected : ∃ j < path.edgeLength, coordinate p shift (s.val+j) = 1 := by
    by_cases found : ∃ j < path.edgeLength, coordinate p shift (s.val+j) = 1
    · exact found
    · have zero : (∑ j ∈ Finset.range path.edgeLength, coordinate p shift (s.val+j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j inside
        exact (coordinate_binary p positive shift (s.val+j)).resolve_right
          (fun hj => found ⟨j,Finset.mem_range.mp inside,hj⟩)
      omega
  obtain ⟨j,jlt,paid⟩ := selected
  let i : Fin path.edgeLength := ⟨j,jlt⟩
  refine ⟨path.edgeAt i,(path.mem_edges _).mpr ⟨i,rfl⟩,?_⟩
  rw [CycleIntervalDemand.edgeAt_eq,mem_cut,Fin.val_ofNat,period_mod p positive]
  exact paid

theorem marginal_numerator {n D k : ℕ} [NeZero n] (p : Prefix n D k) (positive : 0 < D) (i : Fin n) :
    (∑ r ∈ Finset.range D, if arc i ∈ cut p r then (1 : ℤ) else 0) = p.mass (i.val+1)-p.mass i.val := by
  rw [← sum_coordinate_over_shifts p positive]
  apply Finset.sum_congr rfl
  intro r _
  rcases coordinate_binary p positive r i.val with z | o
  · have absent : arc i ∉ cut p r := fun h => by have := (mem_cut p r i).mp h; omega
    simp [absent,z]
  · simp [(mem_cut p r i).mpr o,o]

end DirectedFlowCutGap.CircularCycleCuts
