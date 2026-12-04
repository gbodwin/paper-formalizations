import DirectedFlowCutGap.WeakDecompositionDemandLightLayers
import DirectedFlowCutGap.RationalEdgeDecomposition

/-! Compute the original demands, clipped total and light marks from a
rational input. The caller supplies the original universal factor. -/

namespace DirectedFlowCutGap.RationalDemandLightLayerGuard

open scoped NNReal NNRat ENNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands demands_iff)
open RationalEdgeDecomposition (originalWeight originalWeight_eq)
open WeakDecomposition
open ExactFlowCutGap

variable {n : ℕ}

private def clipped (A : Adjacency n) (w : Weights n) (e : Fin n × Fin n) : ℚ≥0 :=
  min 1 (originalWeight A w e)

private def clippedTotal (A : Adjacency n) (w : Weights n) : ℚ≥0 :=
  ∑ e, clipped A w e

private def cutoff (k factor : ℕ) : ℚ≥0 := (4 * (factor : ℚ≥0) * (k : ℚ≥0))⁻¹

private def marks (A : Adjacency n) (w : Weights n) (d : ℚ≥0) : Adjacency n :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    let q := clipped A w (u,v)
    decide (0 < q ∧ q ≤ d)

private def targets (D : List (Fin n × Fin n)) (s : Fin n) : List (Fin n) :=
  D.filterMap fun (u,v) => if u = s then some v else none

/-- Test the size conditions and all original demand endpoints using the given
factor for the cutoff. Each light bit is computed once before the row checks. -/
def accepts (A : Adjacency n) (w : Weights n) (k j factor : ℕ) : Bool :=
  decide (0 < n ∧ n ≤ k ∧ j ≤ k ∧ (j : ℚ≥0) * clippedTotal A w ≤ k) &&
    let light := marks A w (cutoff k factor)
    let D := demands A w
    lightLabelGuard (fun e => A[e.1.val][e.2.val]) (fun e => light[e.1.val][e.2.val]) (targets D) j

private theorem clipped_eq (A : Adjacency n) (w : Weights n) (e : Fin n × Fin n) :
    (clipped A w e : ℝ≥0) = actualEdgeWeight (graph A) (fun a => min 1 (weights w a)) e := by
  rw [clipped, NNRat.cast_min, NNRat.cast_one, originalWeight_eq]
  by_cases isArc : (graph A).Adj e.1 e.2
  · rw [actualEdgeWeight_of_adj _ _ isArc, actualEdgeWeight_of_adj _ _ isArc]
  · rw [actualEdgeWeight_of_not_adj _ _ isArc, actualEdgeWeight_of_not_adj _ _ isArc]
    exact min_eq_right zero_le

private theorem clippedTotal_eq (A : Adjacency n) (w : Weights n) :
    (clippedTotal A w : ℝ≥0) = totalEdgeWeight (graph A) (fun a => min 1 (weights w a)) := by
  simp only [clippedTotal, NNRat.cast_sum, clipped_eq]
  exact_mod_cast sum_actualEdgeWeight (graph A) (fun a => min 1 (weights w a))

private theorem cutoff_eq (k factor : ℕ) :
    (cutoff k factor : ℝ≥0) = originalLightCutoff k factor := by
  simp only [cutoff, originalLightCutoff, NNRat.cast_inv, NNRat.cast_mul,
    NNRat.cast_natCast, NNRat.cast_ofNat]

/-- Acceptance supplies the original demand-path count bound and the size
conditions for the original clipped weight budget. -/
theorem accepts_path_count (A : Adjacency n) (w : Weights n) (k j factor : ℕ)
    (accept : accepts A w k j factor = true) :
    0 < n ∧ n ≤ k ∧ j ≤ k ∧
      (j : ℝ≥0) * totalEdgeWeight (graph A) (fun a => min 1 (weights w a)) ≤ k ∧
      ∀ s t, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) →
        ∀ p : SimplePath (graph A) s t,
          (p.edges.filter fun e => 0 < lightWeight (graph A) (fun a => min 1 (weights w a))
            (originalLightCutoff k factor) e).card ≤ j := by
  obtain ⟨size, guard⟩ := Bool.and_eq_true_iff.mp accept
  obtain ⟨hn, nk, jk, mass⟩ := of_decide_eq_true size
  have clippedMass : (j : ℝ≥0) * totalEdgeWeight (graph A) (fun a => min 1 (weights w a)) ≤ k := by
    simpa only [NNRat.cast_mul, NNRat.cast_natCast, clippedTotal_eq] using
      (NNRat.cast_le (K := ℝ≥0)).mpr mass
  refine ⟨hn, nk, jk, clippedMass, ?_⟩
  intro s t far p
  apply lightCount_of_guard p _ _ (fun e => A[e.1.val][e.2.val])
    (fun e => (marks A w (cutoff k factor))[e.1.val][e.2.val]) (targets (demands A w))
    (fun e he => (mem_graphEdges (graph A) e).mp he) ?_ ?_ guard
  · intro e _ positive
    have comparison : clipped A w e ≤ cutoff k factor ↔
        actualEdgeWeight (graph A) (fun a => min 1 (weights w a)) e ≤ originalLightCutoff k factor := by
      rw [← NNRat.cast_le (K := ℝ≥0), cutoff_eq, clipped_eq]
    rw [lightWeight] at positive
    have within := comparison.mpr (by
      split at positive
      · assumption
      · exact (lt_irrefl _ positive).elim)
    have positiveQ : 0 < clipped A w e := by
      rw [← NNRat.cast_lt (K := ℝ≥0), NNRat.cast_zero, clipped_eq]
      simpa [comparison.mp within] using positive
    rcases e with ⟨u,v⟩
    simp only [marks, Vector.getElem_ofFn, Fin.eta, decide_eq_true_eq]
    exact ⟨positiveQ, within⟩
  · apply List.mem_filterMap.mpr
    exact ⟨(s,t), (demands_iff A w _).mpr far, by simp⟩

/-- If the supplied factor is exact, acceptance certifies a short cut family
at the original rational input's total weight. -/
theorem accepts_sound (A : Adjacency n) (w : Weights n) (k j factor : ℕ)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    (accept : accepts A w k j factor = true) :
    let W := totalEdgeWeight (graph A) (weights w)
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges (graph A) ∧
          IsIntegralEdgeCut (graph A) (X i) (edgeThresholdDemands (graph A) (weights w))) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
          16 * α * (weights w e : ℝ) := by
  obtain ⟨hn, nk, jk, size, count⟩ := accepts_path_count A w k j factor accept
  apply edge_uniform_of_demand_light_count_at_scale hn nk jk (graph A) (weights w) size
  simpa only [← exactFactor] using count

end DirectedFlowCutGap.RationalDemandLightLayerGuard
