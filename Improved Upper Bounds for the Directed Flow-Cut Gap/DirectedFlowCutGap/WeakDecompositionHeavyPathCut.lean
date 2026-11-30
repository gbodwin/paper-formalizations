import DirectedFlowCutGap.WeakDecompositionHeavyEdgeHorizon

/-! A uniform family can consist of the heavy-edge cut alone when the
allowed loss bounds the length of each demand path avoiding those edges. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal ENNReal BigOperators
open WeakDecomposition

theorem heavyEdges_cut_of_avoiding_path_bound {n : ℕ} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (loss : ℝ) (nonnegative : 0 ≤ loss)
    (bound : ∀ s t, (s,t) ∈ edgeThresholdDemands G w → ∀ p : SimplePath G s t,
      p.EdgeAvoids (heavyEdges G w loss) → (p.edges.card : ℝ) ≤ loss) :
    IsIntegralEdgeCut G (heavyEdges G w loss) (edgeThresholdDemands G w) := by
  classical
  intro s t demand p
  by_contra miss
  have avoids : p.EdgeAvoids (heavyEdges G w loss) := fun e member chosen => miss ⟨e,member,chosen⟩
  have long : 1 ≤ p.edgeWeight w := (coe_le_edgeDistance_iff G w s t 1).mp demand p
  have hasEdge : p.edges.Nonempty := by
    by_contra absent
    rw [Finset.not_nonempty_iff_eq_empty] at absent
    simp [SimplePath.edgeWeight,absent] at long
  have light (e : Fin n × Fin n) (member : e ∈ p.edges) : loss*(w e : ℝ) < 1 := by
    apply lt_of_not_ge
    intro heavy
    exact avoids e member ((mem_heavyEdges G w loss e).mpr ⟨p.edges_subset_graphEdges member,heavy⟩)
  obtain ⟨e,member⟩ := hasEdge
  have strict : (∑ e ∈ p.edges, loss*(w e : ℝ)) < ∑ _e ∈ p.edges, (1 : ℝ) :=
    Finset.sum_lt_sum (fun a included => (light a included).le) ⟨e,member,light e member⟩
  have scaled : loss ≤ loss*(p.edgeWeight w : ℝ) := by
    have atLeastOne : (1 : ℝ) ≤ (p.edgeWeight w : ℝ) := by exact_mod_cast long
    simpa only [mul_one] using mul_le_mul_of_nonneg_left atLeastOne nonnegative
  have total : (∑ e ∈ p.edges, loss*(w e : ℝ)) = loss*(p.edgeWeight w : ℝ) := by
    simp only [SimplePath.edgeWeight,NNReal.coe_sum,Finset.mul_sum]
  rw [total] at strict
  have small : loss*(p.edgeWeight w : ℝ) < (p.edges.card : ℝ) := by simpa using strict
  exact (not_lt_of_ge (bound s t demand p avoids)) (scaled.trans_lt small)

theorem edge_uniform_single_cut_of_large_factor {n : ℕ} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (large : ((n-1 : ℕ) : ℝ) ≤ 16*(efg n (totalEdgeWeight G w) : ℝ)) :
    let α : ℝ := efg n (totalEdgeWeight G w)
    ∃ X : Fin 1 → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, (Finset.univ.filter fun i => e ∈ X i).card ≤ 16*α*(w e : ℝ) := by
  classical
  let α : ℝ := efg n (totalEdgeWeight G w)
  let H := heavyEdges G w (16*α)
  have nonnegative : 0 ≤ 16*α := by positivity
  refine ⟨fun _ => H,fun _ => ⟨fun e selected => ((mem_heavyEdges G w (16*α) e).mp selected).1,?_⟩,?_⟩
  · apply heavyEdges_cut_of_avoiding_path_bound G w (16*α) nonnegative
    intro s t _ p _
    have length := p.edgeLength_lt_card
    rw [Fintype.card_fin] at length
    have count : p.edges.card ≤ n-1 := by rw [p.card_edges]; omega
    exact (show (p.edges.card : ℝ) ≤ ((n-1 : ℕ) : ℝ) by exact_mod_cast count).trans large
  · intro e
    by_cases selected : e ∈ H
    · have allowed := ((mem_heavyEdges G w (16*α) e).mp selected).2
      simpa [selected] using allowed
    · simpa [selected] using mul_nonneg nonnegative (w e).coe_nonneg

end DirectedFlowCutGap.ExactFlowCutGap
