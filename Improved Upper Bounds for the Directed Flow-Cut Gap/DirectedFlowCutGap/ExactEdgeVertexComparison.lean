import DirectedFlowCutGap.ExactEdgeFactorVertexCount
import DirectedFlowCutGap.ExactEdgeWeightPadding
import DirectedFlowCutGap.FiniteGraphRelabeling
import DirectedFlowCutGap.VertexToEdgeReduction
import DirectedFlowCutGap.EdgeToVertexReduction

/-! The two comparisons in Theorem 5. Relabeling discharges the abstract
oracles on the actual finite vertex sets produced by the reductions. -/
namespace DirectedFlowCutGap.ExactFlowCutGap
open scoped NNReal
noncomputable section

theorem vertex_round_at_card {U : Type} [Fintype U] [DecidableEq U]
    (G : Digraph U) (z c : U → ℝ≥0) :
    ∃ Y : Finset U, IsIntegralCut G Y (thresholdDemands G z) ∧
      cutCost c Y ≤ (vfg (Fintype.card U) (totalWeight z) : ℝ≥0) * weightedCost c z := by
  let e := Fintype.equivFin U
  let H : Digraph (Fin (Fintype.card U)) := ⟨fun a b => G.Adj (e.symm a) (e.symm b)⟩
  have adj : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b) := by simp [H]
  have total : totalWeight (fun b => z (e.symm b)) = totalWeight z :=
    e.symm.sum_comp z
  obtain ⟨Y,valid,price⟩ := (vfg_bound _ _ H _ total).round (fun b => c (e.symm b))
  have cost : cutCost c (Y.image e.symm) = cutCost (fun b => c (e.symm b)) Y :=
    Finset.sum_image (fun _ _ _ _ h => e.symm.injective h)
  have weight : weightedCost (fun b => c (e.symm b)) (fun b => z (e.symm b)) =
      weightedCost c z := e.symm.sum_comp (fun a => c a * z a)
  refine ⟨Y.image e.symm,?_,?_⟩
  · simpa only [Equiv.symm_apply_apply] using
      FiniteGraphRelabeling.threshold_cut_pullback e adj _ Y valid
  · rw [cost,← weight]
    exact NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_mul,NNReal.coe_natCast] using price)

theorem efg_le_four_of_vertex_bounds (n : ℕ) (W : ℝ≥0) (k : ℕ)
    (bounds : ∀ m ≤ 2*n*(n.log2+4), ∀ B ≤ 4*W, vfg m B ≤ k) :
    efg n W ≤ 4*k := by
  apply efg_le
  intro G w mass
  have oracle : EdgeToVertex.BoundedVertexRoundingOracle.{0}
      (2 * Fintype.card (Fin n) * ((Fintype.card (Fin n)).log2 + 4))
      (4 * totalEdgeWeight G w) k := by
    rw [Fintype.card_fin,mass]
    intro U _ _ H z c size budget
    obtain ⟨Y,valid,le⟩ := vertex_round_at_card H z c
    exact ⟨Y,valid,le.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (bounds _ size _ budget)) zero_le)⟩
  refine ⟨by positivity,?_⟩
  intro c
  obtain ⟨X,arcs,valid,cost⟩ :=
    EdgeToVertex.threshold_round_of_bounded_vertex_oracle G w c k oracle
  refine ⟨X,arcs,valid,?_⟩
  exact_mod_cast cost

theorem theorem30 (n : ℕ) (W : ℝ≥0) :
    ∃ m ≤ 2*n*(n.log2+4), ∃ B ≤ 4*W, efg n W ≤ 4 * vfg m B := by
  by_contra! fail
  have positive := fail 0 (Nat.zero_le _) 0 zero_le
  have bounds : ∀ m ≤ 2*n*(n.log2+4), ∀ B ≤ 4*W, vfg m B ≤ (efg n W-1)/4 := by
    intro m size B budget
    have := fail m size B budget
    omega
  have := efg_le_four_of_vertex_bounds n W _ bounds
  omega

theorem edge_round_at_card {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]
    (G : Digraph U) (w : U × U → ℝ≥0) {W : ℝ≥0} (budget : totalEdgeWeight G w ≤ W) :
    HasEdgeRoundingFactor G w (efg (Fintype.card U) W : ℝ) := by
  classical
  let e := Fintype.equivFin U
  let H : Digraph (Fin (Fintype.card U)) := ⟨fun a b => G.Adj (e.symm a) (e.symm b)⟩
  let z := fun p : Fin (Fintype.card U) × Fin (Fintype.card U) =>
    w (e.symm p.1,e.symm p.2)
  have adj : ∀ s t, H.Adj s t ↔ ∃ a b, e.toEmbedding a = s ∧ e.toEmbedding b = t ∧ G.Adj a b := by
    intro s t
    constructor
    · exact fun h => ⟨e.symm s,e.symm t,e.apply_symm_apply s,e.apply_symm_apply t,h⟩
    · rintro ⟨a,b,rfl,rfl,h⟩
      simpa only [H,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using h
  have total : totalEdgeWeight H z = totalEdgeWeight G w := by
    unfold totalEdgeWeight graphEdges
    rw [Finset.sum_filter,Finset.sum_filter]
    exact (e.symm.prodCongr e.symm).sum_comp
      (fun p => if G.Adj p.1 p.2 then w p else 0)
  have yes := efg_round_atMost Fintype.card_pos H z (total.trans_le budget)
  have pull := (edge_factor_embedding_iff e.toEmbedding G H adj z _).mp yes
  simpa only [z,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using pull

theorem theorem31 (n : ℕ) (W : ℝ≥0) : vfg n W ≤ efg (2*n) W := by
  apply vfg_le
  intro G w total
  have oracle : VertexToEdge.BoundedEdgeRoundingOracle.{0} (2 * Fintype.card (Fin n))
      (totalWeight w) (efg (2*n) W) := by
    rw [Fintype.card_fin,total]
    intro U _ _ H c z size budget
    cases isEmpty_or_nonempty U with
    | inl empty =>
      exact ⟨∅,fun s => isEmptyElim s,by simp [edgeCutCost]⟩
    | inr inhabited =>
      obtain ⟨Y,_,valid,le⟩ := (edge_round_at_card H z budget).round c
      have larger : (efg (Fintype.card U) W : ℝ) ≤ (efg (2*n) W : ℝ) :=
        Nat.cast_le.mpr (efg_mono_vertex_count size W)
      refine ⟨Y,valid,NNReal.coe_le_coe.mp ?_⟩
      rw [NNReal.coe_mul,NNReal.coe_natCast]
      exact le.trans (mul_le_mul_of_nonneg_right larger (NNReal.coe_nonneg _))
  simpa only [NNReal.coe_natCast] using
    VertexToEdge.hasVertexRoundingFactor_of_bounded_edge_oracle G w (efg (2*n) W) oracle

/-- Edge and vertex gaps compared in both directions, including the zero
size and zero total cases. -/
theorem theorem5 (n : ℕ) (W : ℝ≥0) :
    (∃ m ≤ 2*n*(n.log2+4), ∃ B ≤ 4*W, efg n W ≤ 4 * vfg m B) ∧
    vfg n W ≤ efg (2*n) W :=
  ⟨theorem30 n W,theorem31 n W⟩

end
end DirectedFlowCutGap.ExactFlowCutGap
