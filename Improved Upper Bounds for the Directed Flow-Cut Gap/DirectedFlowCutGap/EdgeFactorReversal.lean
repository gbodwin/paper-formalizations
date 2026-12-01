import DirectedFlowCutGap.EdgeRounding

/-! Reversing every arc preserves the weighted edge rounding problem after
reversing paths, thresholds, costs, and the returned cut. -/
namespace DirectedFlowCutGap.EdgeFactorReversal

open scoped BigOperators NNReal ENNReal

variable {V : Type*}

def reverseGraph (G : Digraph V) : Digraph V where
  Adj a b := G.Adj b a

@[simp] theorem reverseGraph_reverse (G : Digraph V) : reverseGraph (reverseGraph G) = G := by
  cases G
  rfl

def reversePath {G : Digraph V} {s t : V} (p : SimplePath G s t) : SimplePath (reverseGraph G) t s where
  edgeLength := p.edgeLength
  vertex i := p.vertex i.rev
  source_eq := by simpa only [Fin.rev_zero] using p.target_eq
  target_eq := by simpa only [Fin.rev_last] using p.source_eq
  injective := fun _ _ equal => Fin.rev_inj.mp (p.injective equal)
  adjacent i := by
    simpa only [reverseGraph, Fin.rev_succ, Fin.rev_castSucc] using p.adjacent i.rev

private theorem reverse_edgeAt {G : Digraph V} {s t : V} (p : SimplePath G s t) (i : Fin p.edgeLength) :
    (reversePath p).edgeAt i = (p.edgeAt i.rev).swap := by
  simp only [reversePath, SimplePath.edgeAt, Fin.rev_castSucc, Fin.rev_succ, Prod.swap_prod_mk]

variable [DecidableEq V]

theorem reversePath_edges {G : Digraph V} {s t : V} (p : SimplePath G s t) :
    (reversePath p).edges = p.edges.map (Equiv.prodComm V V).toEmbedding := by
  ext e
  rw [SimplePath.mem_edges, Finset.mem_map]
  constructor
  · rintro ⟨i, equal⟩
    exact ⟨p.edgeAt i.rev, p.edgeAt_mem_edges i.rev, (reverse_edgeAt p i).symm.trans equal⟩
  · rintro ⟨edge, member, equal⟩
    obtain ⟨i, rfl⟩ := (p.mem_edges edge).mp member
    exact ⟨i.rev, by simpa only [reverse_edgeAt, Fin.rev_rev, Equiv.toEmbedding_apply,
      Equiv.prodComm_apply] using equal⟩

theorem reversePath_weight {G : Digraph V} {s t : V} (p : SimplePath G s t) (w : V × V → ℝ≥0) :
    (reversePath p).edgeWeight (fun e => w e.swap) = p.edgeWeight w := by
  simp only [SimplePath.edgeWeight, reversePath_edges, Finset.sum_map, Equiv.toEmbedding_apply,
    Equiv.prodComm_apply, Prod.swap_swap]

theorem threshold_reverse (G : Digraph V) (w : V × V → ℝ≥0) (s t : V) :
    (t,s) ∈ edgeThresholdDemands (reverseGraph G) (fun e => w e.swap) ↔ (s,t) ∈ edgeThresholdDemands G w := by
  change (1 : ℝ≥0∞) ≤ edgeDistance (reverseGraph G) _ t s ↔ (1 : ℝ≥0∞) ≤ edgeDistance G w s t
  rw [le_edgeDistance_iff, le_edgeDistance_iff]
  constructor
  · intro far p
    simpa only [reversePath_weight] using far (reversePath p)
  · intro far p
    have equal := reversePath_weight p (fun e => w e.swap)
    simp only [Prod.swap_swap] at equal
    rw [← equal]
    exact far (reversePath p)

variable [Fintype V]

omit [DecidableEq V] in
theorem graphEdges_reverse (G : Digraph V) :
    (graphEdges (reverseGraph G)).map (Equiv.prodComm V V).toEmbedding = graphEdges G := by
  ext e
  rw [Finset.mem_map]
  constructor
  · rintro ⟨edge, member, rfl⟩
    exact (mem_graphEdges G edge.swap).mpr ((mem_graphEdges (reverseGraph G) edge).mp member)
  · intro member
    exact ⟨e.swap, (mem_graphEdges (reverseGraph G) e.swap).mpr ((mem_graphEdges G e).mp member),
      Prod.swap_swap e⟩

omit [DecidableEq V] in
theorem total_reverse (G : Digraph V) (w : V × V → ℝ≥0) :
    totalEdgeWeight (reverseGraph G) (fun e => w e.swap) = totalEdgeWeight G w := by
  conv_rhs => rw [totalEdgeWeight, ← graphEdges_reverse G, Finset.sum_map]
  rfl

omit [DecidableEq V] in
private theorem weighted_reverse (G : Digraph V) (c w : V × V → ℝ≥0) :
    weightedEdgeCost (reverseGraph G) (fun e => c e.swap) (fun e => w e.swap) = weightedEdgeCost G c w := by
  conv_rhs => rw [weightedEdgeCost, ← graphEdges_reverse G, Finset.sum_map]
  rfl

/-- A factor for the reversed instance transfers with the same total weight and factor. -/
theorem transfer_factor (G : Digraph V) (w : V × V → ℝ≥0) {α : ℝ}
    (bound : HasEdgeRoundingFactor (reverseGraph G) (fun e => w e.swap) α) : HasEdgeRoundingFactor G w α := by
  refine ⟨bound.nonneg, fun c => ?_⟩
  obtain ⟨X, arcs, valid, cost⟩ := bound.round (fun e => c e.swap)
  have actual : X.map (Equiv.prodComm V V).toEmbedding ⊆ graphEdges G := by
    rw [← graphEdges_reverse G]
    exact Finset.map_subset_map.mpr arcs
  refine ⟨X.map (Equiv.prodComm V V).toEmbedding, actual, ?_, ?_⟩
  · intro s t far p
    obtain ⟨e, pathEdge, cutEdge⟩ := valid t s ((threshold_reverse G w s t).mpr far) (reversePath p)
    rw [reversePath_edges] at pathEdge
    obtain ⟨original, reached, same⟩ := Finset.mem_map.mp pathEdge
    exact ⟨original, reached, Finset.mem_map.mpr ⟨e, cutEdge, by rw [← same]; exact Prod.swap_swap original⟩⟩
  · rw [edgeCutCost_eq_sum_of_subset G c actual, Finset.sum_map]
    rw [edgeCutCost_eq_sum_of_subset _ _ arcs, weighted_reverse] at cost
    exact cost

theorem factor_reverse_iff (G : Digraph V) (w : V × V → ℝ≥0) (α : ℝ) :
    HasEdgeRoundingFactor (reverseGraph G) (fun e => w e.swap) α ↔ HasEdgeRoundingFactor G w α := by
  refine ⟨transfer_factor G w, fun bound => ?_⟩
  exact transfer_factor (reverseGraph G) (fun e => w e.swap)
    (by simpa only [reverseGraph_reverse, Prod.swap_swap] using bound)

end DirectedFlowCutGap.EdgeFactorReversal
