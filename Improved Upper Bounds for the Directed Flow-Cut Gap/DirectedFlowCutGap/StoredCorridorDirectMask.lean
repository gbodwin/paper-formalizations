import DirectedFlowCutGap.MeasuredDirectDemandMask

namespace DirectedFlowCutGap.StoredCorridorDirectMask

open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands demands_iff weights)
open RationalExactEdgeOracle (Edge directDemandArcs)

private theorem distinct_demand {n : ℕ} (A : Adjacency n) (w : Weights n)
    {s t : Fin n} (listed : (s,t) ∈ demands A w) : s ≠ t := by
  rintro rfl
  have threshold := (demands_iff A w (s,s)).mp listed
  simp [edgeThresholdDemands, edgeDistance_self] at threshold

theorem forced_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (MeasuredDirectDemandMask.forced A (demands A w)).1 =
      DirectDemandWire.mask (directDemandArcs A (demands A w)) := by
  rw [MeasuredDirectDemandMask.forced_value]
  congr 1
  ext e
  simp only [DirectDemandCut.forced, RationalExactEdgeOracle.arcSet_value, Finset.mem_filter,
    mem_graphEdges, directDemandArcs, List.mem_toFinset, List.mem_filter]
  change (A[e.1.val][e.2.val] = true ∧ e ∈ demands A w ∧ e.1 ≠ e.2) ↔
    e ∈ demands A w ∧ A[e.1.val][e.2.val] = true
  constructor
  · rintro ⟨actual, listed, _⟩
    exact ⟨listed, actual⟩
  · rintro ⟨listed, actual⟩
    exact ⟨actual, listed, distinct_demand A w listed⟩

end DirectedFlowCutGap.StoredCorridorDirectMask
