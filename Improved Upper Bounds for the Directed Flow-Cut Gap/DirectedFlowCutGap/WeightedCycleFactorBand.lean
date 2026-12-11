import DirectedFlowCutGap.UniformRationalCycleFactor

/-! A weighted cycle whose threshold demands have a common hop count can
certify its exact factor with the rotated cuts and the cardinality lower bound. -/
namespace DirectedFlowCutGap.WeightedCycleFactorBand

open scoped NNReal ENNReal BigOperators
open UniformCycleEdgeFactor (cycle arc indexedArc graphEdges_cycle)
open PeriodicCycleEdgeFactor (phaseCount spacedCut spaced_actual spaced_valid total_spaced_cost cut_size_lower)
open BinaryFractionalWalkOracle (Adjacency graph)

private abbrev Edge (n : ℕ) := Fin n × Fin n

theorem threshold_eq_of_band {n d : ℕ} [NeZero n] (positive : 0 < d) (w : Edge n → ℝ≥0)
    {lo hi : ℝ≥0} (above : 1 ≤ (d : ℝ≥0)*lo) (below : (((d-1 : ℕ) : ℝ≥0)*hi) < 1)
    (bounds : ∀ e ∈ graphEdges (cycle n), lo ≤ w e ∧ w e ≤ hi) :
    edgeThresholdDemands (cycle n) w = edgeThresholdDemands (cycle n) (PeriodicCycleEdgeFactor.weights n d) := by
  ext ⟨s,t⟩
  change ((1 : ℝ≥0∞) ≤ edgeDistance (cycle n) w s t) ↔
    (1 : ℝ≥0∞) ≤ edgeDistance (cycle n) (PeriodicCycleEdgeFactor.weights n d) s t
  rw [← ENNReal.coe_one,coe_le_edgeDistance_iff,coe_le_edgeDistance_iff]
  apply forall_congr'
  intro p
  have support : p.edges ⊆ graphEdges (cycle n) := by
    intro e member
    exact (mem_graphEdges _ _).mpr (p.edge_adj member)
  have high : p.edgeWeight w ≤ (p.edgeLength : ℝ≥0)*hi := by
    unfold SimplePath.edgeWeight
    calc
      _ ≤ ∑ e ∈ p.edges, hi := Finset.sum_le_sum (fun e member => (bounds e (support member)).2)
      _ = _ := by simp [p.card_edges,nsmul_eq_mul]
  have low : (p.edgeLength : ℝ≥0)*lo ≤ p.edgeWeight w := by
    unfold SimplePath.edgeWeight
    calc
      _ = ∑ e ∈ p.edges, lo := by simp [p.card_edges,nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun e member => (bounds e (support member)).1)
  have periodic : 1 ≤ p.edgeWeight (PeriodicCycleEdgeFactor.weights n d) ↔ d ≤ p.edgeLength := by
    simp only [SimplePath.edgeWeight,PeriodicCycleEdgeFactor.weights,Finset.sum_const,p.card_edges,nsmul_eq_mul,
      ← div_eq_mul_inv]
    rw [le_div_iff₀ (by exact_mod_cast positive : (0 : ℝ≥0) < d),one_mul]
    exact Nat.cast_le
  rw [periodic]
  constructor
  · intro long
    by_contra! short
    have short' : (p.edgeLength : ℝ≥0) ≤ ((d-1 : ℕ) : ℝ≥0) := by exact_mod_cast (show p.edgeLength ≤ d-1 by omega)
    exact (not_le_of_gt ((high.trans (mul_le_mul_of_nonneg_right short' hi.coe_nonneg)).trans_lt below)) long
  · intro dLe
    have dLe' : (d : ℝ≥0) ≤ (p.edgeLength : ℝ≥0) := by exact_mod_cast dLe
    exact above.trans ((mul_le_mul_of_nonneg_right dLe' lo.coe_nonneg).trans low)

private theorem weighted_cost {n : ℕ} [NeZero n] (w prices : Edge n → ℝ≥0) :
    weightedEdgeCost (cycle n) prices w = ∑ s : Fin n, prices (arc s)*w (arc s) := by
  simp only [weightedEdgeCost,graphEdges_cycle,Finset.sum_map,indexedArc]
  rfl

theorem factor_of_rotated_cuts {n d k : ℕ} [NeZero n] (positive : 0 < d) (w : Edge n → ℝ≥0)
    (demandEq : edgeThresholdDemands (cycle n) w = edgeThresholdDemands (cycle n) (PeriodicCycleEdgeFactor.weights n d))
    (fits : ∀ s : Fin n, (phaseCount n d : ℝ≥0) ≤ (n : ℝ≥0)*(k : ℝ≥0)*w (arc s)) :
    HasEdgeRoundingFactor (cycle n) w (k : ℝ) := by
  classical
  refine ⟨by positivity,fun c => ?_⟩
  let budget := (k : ℝ≥0)*weightedEdgeCost (cycle n) c w
  have average : (∑ i : Fin n, edgeCutCost (cycle n) c (spacedCut d i)) ≤ (n : ℝ≥0)*budget := by
    rw [total_spaced_cost positive,Finset.mul_sum]
    unfold budget
    rw [weighted_cost,← mul_assoc,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    calc
      _ ≤ ((n : ℝ≥0)*(k : ℝ≥0)*w (arc s))*c (arc s) := mul_le_mul_of_nonneg_right (fits s) bot_le
      _ = _ := by ring
  have witness : ∃ i : Fin n, edgeCutCost (cycle n) c (spacedCut d i) ≤ budget := by
    by_contra! fails
    have strict := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin n)))
      (f := fun _ => budget) Finset.univ_nonempty (fun i _ => fails i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at strict
    exact (not_lt_of_ge average) strict
  obtain ⟨i,affordable⟩ := witness
  refine ⟨spacedCut d i,spaced_actual d i,?_ ,by exact_mod_cast affordable⟩
  rw [demandEq]
  exact spaced_valid positive i

theorem factor_lower {n d k : ℕ} [NeZero n] (positive : 0 < d) (active : d < n) (w : Edge n → ℝ≥0)
    (demandEq : edgeThresholdDemands (cycle n) w = edgeThresholdDemands (cycle n) (PeriodicCycleEdgeFactor.weights n d))
    (valid : HasEdgeRoundingFactor (cycle n) w (k : ℝ)) :
    (phaseCount n d : ℝ≥0) ≤ (k : ℝ≥0)*totalEdgeWeight (cycle n) w := by
  let c : Edge n → ℝ≥0 := fun _ => 1
  obtain ⟨X,actual,cut,paid⟩ := valid.round c
  rw [demandEq] at cut
  have lower := cut_size_lower positive active actual cut
  have card : phaseCount n d ≤ X.card := by
    rw [phaseCount,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul positive,Nat.mul_comm]
    omega
  rw [edgeCutCost_eq_sum_of_subset _ _ actual] at paid
  have sum : weightedEdgeCost (cycle n) c w = totalEdgeWeight (cycle n) w := by simp [weightedEdgeCost,totalEdgeWeight,c]
  simp only [c,Finset.sum_const,nsmul_eq_mul,mul_one,sum,NNReal.coe_natCast] at paid
  exact (by exact_mod_cast card : (phaseCount n d : ℝ≥0) ≤ (X.card : ℝ≥0)).trans (by exact_mod_cast paid)

theorem least_of_band_certificate {n d k : ℕ} [NeZero n] (positive : 0 < d) (active : d < n)
    (A : Adjacency n) (w : RationalEdgeThresholds.Weights n) (shape : graph A = cycle n)
    (demandEq : edgeThresholdDemands (cycle n) (RationalEdgeThresholds.weights w) =
      edgeThresholdDemands (cycle n) (PeriodicCycleEdgeFactor.weights n d))
    (cap : ∀ s : Fin n, (phaseCount n d : ℝ≥0) ≤ (n : ℝ≥0)*(k : ℝ≥0)*RationalEdgeThresholds.weights w (arc s))
    (below : ((k-1 : ℕ) : ℝ≥0)*totalEdgeWeight (cycle n) (RationalEdgeThresholds.weights w) < (phaseCount n d : ℝ≥0)) :
    RationalInstanceEdgeFactor.least A w = k := by
  apply le_antisymm
  · apply RationalInstanceEdgeFactor.least_le_of_factor A w k
    rw [shape]
    exact factor_of_rotated_cuts positive _ demandEq cap
  · by_contra! smaller
    have valid : HasEdgeRoundingFactor (cycle n) (RationalEdgeThresholds.weights w) (RationalInstanceEdgeFactor.least A w : ℝ) := by
      rw [← shape]
      exact RationalInstanceEdgeFactor.least_valid A w
    have lower := factor_lower positive active _ demandEq valid
    have predecessor : (RationalInstanceEdgeFactor.least A w : ℝ≥0) ≤ ((k-1 : ℕ) : ℝ≥0) := by
      exact_mod_cast (show RationalInstanceEdgeFactor.least A w ≤ k-1 by omega)
    exact (not_le_of_gt below) (lower.trans (mul_le_mul_of_nonneg_right predecessor bot_le))

end DirectedFlowCutGap.WeightedCycleFactorBand
