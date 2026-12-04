import DirectedFlowCutGap.WeakDecompositionPositiveArcCount
import DirectedFlowCutGap.ExactEdgeWeightPadding

/-! A short uniform edge family can depend on arcs used by the original
demand paths. Other arcs may contribute to the original weight budget
without contributing to the number of cuts. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

noncomputable section
open scoped NNReal ENNReal BigOperators
open WeakDecomposition

/-- Actual arcs lying on at least one simple path for an original
threshold demand. -/
def demandPathArcs {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    Finset (Fin n × Fin n) := by
  classical
  exact (graphEdges G).filter fun e =>
    ∃ s t, (s,t) ∈ edgeThresholdDemands G w ∧ ∃ p : SimplePath G s t, e ∈ p.edges

theorem demandPathArcs_covers {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {s t : Fin n} (far : (s,t) ∈ edgeThresholdDemands G w) (p : SimplePath G s t) :
    p.edges ⊆ demandPathArcs G w := by
  classical
  intro e inside
  exact Finset.mem_filter.mpr ⟨p.edges_subset_graphEdges inside, s, t, far, p, inside⟩

/-- A supplied arc set may contain extra arcs. Only its positive actual
arcs count toward the horizon, and the budget and factor are those of G. -/
theorem edge_uniform_on_covering_arcs {n k : Nat} (hn : 0 < n) (hk : 0 < k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (kept : Finset (Fin n × Fin n))
    (covers : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      ∀ p : SimplePath G s t, p.edges ⊆ kept)
    (few : (positiveArcs (restrictEdges G kept) w).card ≤ k) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    let T := smallMassHorizon n k W α
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges (restrictEdges G kept) ∧
        IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤ 8*α*(w e : ℝ) := by
  classical
  let H := restrictEdges G kept
  let W := totalEdgeWeight G w
  let α : ℝ := efg n W
  let T := smallMassHorizon n k W α
  have subgraph : graphEdges H ⊆ graphEdges G := by
    intro e present
    exact (mem_graphEdges G e).mpr ((mem_graphEdges H e).mp present).1
  have total_le : totalEdgeWeight H w ≤ W :=
    Finset.sum_le_sum_of_subset subgraph
  have oracle : HasEdgeRoundingFactor H w α := efg_round_atMost hn H w total_le
  have lift (X : Finset (Fin n × Fin n))
      (valid : IsIntegralEdgeCut H X (edgeThresholdDemands H w)) :
      IsIntegralEdgeCut G X (edgeThresholdDemands G w) := by
    intro s t far p
    have localFar : (s,t) ∈ edgeThresholdDemands H w := by
      apply (coe_le_edgeDistance_iff H w s t 1).mpr
      intro q
      exact (coe_le_edgeDistance_iff G w s t 1).mp far q.forgetRestriction
    obtain ⟨e,onPath,hit⟩ := valid s t localFar (p.restrictTo kept (covers s t far p))
    exact ⟨e,onPath,hit⟩
  by_cases pos : 0 < α
  · let δ := (4*α*(k : ℝ))⁻¹
    have nonneg : 0 ≤ δ := by dsimp only [δ]; positivity
    have small : α*smallEdgeMass H w δ ≤ 1/4 := by
      have count : ((positiveArcs H w).card : ℝ) ≤ k := Nat.cast_le.mpr few
      have bound := (smallEdgeMass_le_positive_arc_count H w δ nonneg).trans
        (mul_le_mul_of_nonneg_right count nonneg)
      exact (mul_le_mul_of_nonneg_left bound pos.le).trans_eq (by dsimp only [δ]; field_simp)
    obtain ⟨X,valid,marginal⟩ := edge_family_of_small_mass_atMost H w α k W total_le
      (Fintype.card_fin n) hn hk pos oracle small
    exact ⟨X,fun i => ⟨(valid i).1,lift (X i) (valid i).2⟩,marginal⟩
  · have zero : α = 0 := le_antisymm (le_of_not_gt pos) oracle.nonneg
    obtain ⟨Y,ok,cost⟩ := oracle.real_cost_round (fun _ => 1) (fun _ => zero_le_one)
    have zero_card : (Y.card : ℝ) ≤ 0 := by simpa [zero] using cost
    have empty : Y = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (by exact_mod_cast zero_card))
    subst Y
    refine ⟨fun _ : Fin T => ∅,fun _ => ⟨Finset.empty_subset _,lift ∅ ok.2⟩,?_⟩
    intro e
    simp only [Finset.notMem_empty,Finset.filter_false,Finset.card_empty,Nat.cast_zero,zero_div]
    positivity

/-- The family needs only the positive arcs that lie on original demand
paths. Each selected arc belongs to that same path support. -/
theorem edge_uniform_at_demand_path_positive_arc_count {n : Nat} (hn : 0 < n)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    let kept := demandPathArcs G w
    let k := max 1 (positiveArcs (restrictEdges G kept) w).card
    let T := smallMassHorizon n k W α
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges (restrictEdges G kept) ∧
        IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤ 8*α*(w e : ℝ) :=
  edge_uniform_on_covering_arcs hn (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    G w (demandPathArcs G w) (fun _ _ far p => demandPathArcs_covers G w far p)
    (le_max_right _ _)

end
end DirectedFlowCutGap.ExactFlowCutGap
