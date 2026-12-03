import DirectedFlowCutGap.PotentialBandCut
import DirectedFlowCutGap.EdgeRounding

/-! The exact shifted grid gives the all-cost factor one when a single
potential certifies the threshold demands and each actual edge length. -/
namespace DirectedFlowCutGap.PotentialBandCut

open BinaryFractionalWalkOracle (graph)

open scoped NNReal BigOperators

variable {n period : Nat}

theorem factor_one (A : Vector (Vector Bool n) n) (potential : Fin n → Nat)
    (positive : 0 < period) (w : Fin n × Fin n → ℝ≥0)
    (monotone : ∀ e ∈ graphEdges (graph A), potential e.1 ≤ potential e.2)
    (step : ∀ e ∈ graphEdges (graph A),
      ((potential e.2-potential e.1 : Nat) : ℝ≥0) ≤ period*w e)
    (separated : ∀ s t, (s,t) ∈ edgeThresholdDemands (graph A) w →
      Nonempty (SimplePath (graph A) s t) → potential s+period ≤ potential t) :
    HasEdgeRoundingFactor (graph A) w 1 := by
  classical
  let G := graph A
  refine ⟨zero_le_one,fun price => ?_⟩
  let X := cut A potential period
  have enough : ∑ k ∈ Finset.range period, edgeCutCost G price (X k) ≤
      (period : ℝ≥0)*weightedEdgeCost G price w := calc
    _ = ∑ k ∈ Finset.range period, ∑ e ∈ graphEdges G, if e ∈ X k then price e else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [edgeCutCost_eq_sum_of_subset G price (cut_edges A potential period k),← Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (cut_edges A potential period k)]
    _ = ∑ e ∈ graphEdges G, (((Finset.range period).filter fun k => e ∈ X k).card : ℝ≥0)*price e := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]
    _ ≤ ∑ e ∈ graphEdges G, ((period : ℝ≥0)*w e)*price e := by
      apply Finset.sum_le_sum
      intro e actual
      have visits := edge_count A potential positive e.1 e.2 (monotone e actual)
      have coeVisits : (((Finset.range period).filter fun k => e ∈ X k).card : ℝ≥0) ≤
          (potential e.2-potential e.1 : Nat) := by
        obtain ⟨u,v⟩ := e
        exact_mod_cast visits
      exact mul_le_mul_of_nonneg_right (coeVisits.trans (step e actual)) bot_le
    _ = (period : ℝ≥0)*weightedEdgeCost G price w := by
      unfold weightedEdgeCost
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
  have selected : ∃ k ∈ Finset.range period, edgeCutCost G price (X k) ≤ weightedEdgeCost G price w := by
    by_contra! expensive
    have nonempty : (Finset.range period).Nonempty := ⟨0,Finset.mem_range.mpr positive⟩
    have tooMuch := Finset.sum_lt_sum_of_nonempty nonempty expensive
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at tooMuch
    exact (not_lt_of_ge enough) tooMuch
  obtain ⟨k,_,priceBound⟩ := selected
  refine ⟨X k,cut_edges A potential period k,cut_demands A potential positive k _ separated,?_⟩
  rw [one_mul]
  exact_mod_cast priceBound

end DirectedFlowCutGap.PotentialBandCut
