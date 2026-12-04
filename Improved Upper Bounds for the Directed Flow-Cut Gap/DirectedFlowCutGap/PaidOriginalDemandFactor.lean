import DirectedFlowCutGap.EdgeRounding
import DirectedFlowCutGap.RationalCheckedReplacementFactor
import DirectedFlowCutGap.HeavyResidualSurplusQuota

/-! Exact all-cost reduction when some arcs already fit their full deletion
allowance. The residual cuts still serve the original demand relation. -/
namespace DirectedFlowCutGap.PaidOriginalDemandFactor

open scoped BigOperators NNReal ENNReal
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem residual_edges (G : Digraph V) (paid : Finset (V × V)) :
    graphEdges (edgeDeletedGraph G paid) = graphEdges G \ paid := by
  ext e
  simp [mem_graphEdges, edgeDeletedGraph]

omit [Fintype V] in
private theorem residual_cut {G : Digraph V} {D : Set (V × V)} {paid X : Finset (V × V)}
    (valid : IsIntegralEdgeCut G X D) :
    IsIntegralEdgeCut (edgeDeletedGraph G paid) (X \ paid) D := by
  intro s t demand path
  obtain ⟨e, appears, picked⟩ := valid s t demand path.forgetEdgeDeletion
  exact ⟨e, appears, Finset.mem_sdiff.mpr ⟨picked, path.forgetEdgeDeletion_avoids e appears⟩⟩

omit [Fintype V] in
private theorem lifted_cut {G : Digraph V} {D : Set (V × V)} {paid X : Finset (V × V)}
    (valid : IsIntegralEdgeCut (edgeDeletedGraph G paid) X D) :
    IsIntegralEdgeCut G (X ∪ paid) D := by
  classical
  intro s t demand path
  by_cases hit : ∃ e ∈ path.edges, e ∈ paid
  · obtain ⟨e, appears, picked⟩ := hit
    exact ⟨e, appears, Finset.mem_union_right _ picked⟩
  · have avoids : path.EdgeAvoids paid := fun e appears picked => hit ⟨e, appears, picked⟩
    obtain ⟨e, appears, picked⟩ := valid s t demand (path.liftEdgeAvoiding paid avoids)
    exact ⟨e, appears, Finset.mem_union_left _ picked⟩

/-- If each paid arc has allowance at least one, rounding at the original
factor is equivalent to rounding on the residual graph for the original
demands. In particular this reduction does not introduce new demands. -/
theorem residual_iff (G : Digraph V) (w : V × V → ℝ≥0) (α : ℝ)
    (nonneg : 0 ≤ α) (paid : Finset (V × V)) (actual : paid ⊆ graphEdges G)
    (fits : ∀ e ∈ paid, (1 : ℝ) ≤ α * (w e : ℝ)) :
    HasEdgeRoundingFactor G w α ↔
      ∀ c : V × V → ℝ≥0, ∃ X : Finset (V × V),
        X ⊆ graphEdges (edgeDeletedGraph G paid) ∧
        IsIntegralEdgeCut (edgeDeletedGraph G paid) X (edgeThresholdDemands G w) ∧
        (edgeCutCost (edgeDeletedGraph G paid) c X : ℝ) ≤
          α * (weightedEdgeCost (edgeDeletedGraph G paid) c w : ℝ) := by
  let H := edgeDeletedGraph G paid
  have arcs : graphEdges H = graphEdges G \ paid := residual_edges G paid
  constructor
  · intro factor c
    let masked : V × V → ℝ≥0 := fun e => if e ∈ paid then 0 else c e
    obtain ⟨X, actualX, valid, bound⟩ := factor.round masked
    have residualActual : X \ paid ⊆ graphEdges H := by
      rw [arcs]
      intro e member
      obtain ⟨inX, outside⟩ := Finset.mem_sdiff.mp member
      exact Finset.mem_sdiff.mpr ⟨actualX inX, outside⟩
    have cutPrice : edgeCutCost H c (X \ paid) = edgeCutCost G masked X := by
      rw [edgeCutCost_eq_sum_of_subset H c residualActual,
        edgeCutCost_eq_sum_of_subset G masked actualX, Finset.sdiff_eq_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      by_cases h : e ∈ paid <;> simp [masked, h]
    have fractionalPrice : weightedEdgeCost H c w = weightedEdgeCost G masked w := by
      unfold weightedEdgeCost
      rw [arcs, Finset.sdiff_eq_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      by_cases h : e ∈ paid <;> simp [masked, h]
    refine ⟨X \ paid, residualActual, residual_cut valid, ?_⟩
    change (edgeCutCost H c (X \ paid) : ℝ) ≤ α * (weightedEdgeCost H c w : ℝ)
    rw [cutPrice, fractionalPrice]
    exact bound
  · intro residual
    refine ⟨nonneg, fun c => ?_⟩
    obtain ⟨X, actualX, valid, bound⟩ := residual c
    have included : X ⊆ graphEdges G := actualX.trans (arcs.symm ▸ Finset.sdiff_subset)
    have disjoint : Disjoint X paid := by
      apply Finset.disjoint_left.mpr
      intro e member hp
      exact (Finset.mem_sdiff.mp (arcs ▸ actualX member)).2 hp
    have unionActual : X ∪ paid ⊆ graphEdges G := Finset.union_subset included actual
    have cutPrice : (edgeCutCost G c (X ∪ paid) : ℝ) =
        (edgeCutCost H c X : ℝ) + ∑ e ∈ paid, (c e : ℝ) := by
      rw [edgeCutCost_eq_sum_of_subset G c unionActual, edgeCutCost_eq_sum_of_subset H c actualX,
        Finset.sum_union disjoint, NNReal.coe_add]
      simp only [NNReal.coe_sum]
    have fractionalPrice : (weightedEdgeCost G c w : ℝ) =
        (weightedEdgeCost H c w : ℝ) + ∑ e ∈ paid, (c e : ℝ) * (w e : ℝ) := by
      unfold weightedEdgeCost
      rw [arcs, ← Finset.sum_sdiff actual (f := fun e => c e * w e), NNReal.coe_add]
      simp only [NNReal.coe_sum, NNReal.coe_mul]
    have paidPrice : (∑ e ∈ paid, (c e : ℝ)) ≤ α * ∑ e ∈ paid, (c e : ℝ) * (w e : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e he
      calc
        (c e : ℝ) = (c e : ℝ) * 1 := (mul_one _).symm
        _ ≤ (c e : ℝ) * (α * (w e : ℝ)) := mul_le_mul_of_nonneg_left (fits e he) (NNReal.coe_nonneg _)
        _ = α * ((c e : ℝ) * (w e : ℝ)) := by ring
    refine ⟨X ∪ paid, unionActual, lifted_cut valid, ?_⟩
    rw [cutPrice, fractionalPrice, mul_add]
    exact add_le_add bound paidPrice

omit [Fintype V] in
/-- Paying only unit-or-longer arcs leaves the threshold demand relation unchanged. -/
theorem thresholdDemands_eq_of_unit (G : Digraph V) (w : V × V → ℝ≥0)
    (paid : Finset (V × V)) (unit : ∀ e ∈ paid, 1 ≤ w e) :
    edgeThresholdDemands (edgeDeletedGraph G paid) w = edgeThresholdDemands G w := by
  ext e
  rcases e with ⟨s,t⟩
  change (1 : ℝ≥0∞) ≤ edgeDistance (edgeDeletedGraph G paid) w s t ↔
    (1 : ℝ≥0∞) ≤ edgeDistance G w s t
  rw [← ENNReal.coe_one, coe_le_edgeDistance_iff, coe_le_edgeDistance_iff]
  constructor
  · intro residual path
    by_cases hit : ∃ e ∈ path.edges, e ∈ paid
    · obtain ⟨e, appears, paidEdge⟩ := hit
      exact (unit e paidEdge).trans (Finset.single_le_sum (f := w) (fun _ _ => zero_le) appears)
    · have avoids : path.EdgeAvoids paid := fun e appears paidEdge => hit ⟨e, appears, paidEdge⟩
      exact residual (path.liftEdgeAvoiding paid avoids)
  · intro original path
    exact original path.forgetEdgeDeletion

/-- Recomputing the residual threshold demands is exact for unit-or-longer
paid arcs at factors at least one. -/
theorem thresholdResidual_iff (G : Digraph V) (w : V × V → ℝ≥0) (α : ℝ)
    (factor : 1 ≤ α) (paid : Finset (V × V)) (actual : paid ⊆ graphEdges G)
    (unit : ∀ e ∈ paid, 1 ≤ w e) :
    HasEdgeRoundingFactor G w α ↔ HasEdgeRoundingFactor (edgeDeletedGraph G paid) w α := by
  have nonneg : 0 ≤ α := zero_le_one.trans factor
  have fits (e : V × V) (member : e ∈ paid) : (1 : ℝ) ≤ α * (w e : ℝ) := by
    have length : (1 : ℝ) ≤ (w e : ℝ) := NNReal.coe_le_coe.mpr (unit e member)
    calc
      1 ≤ α * 1 := by simpa only [mul_one] using factor
      _ ≤ α * (w e : ℝ) := mul_le_mul_of_nonneg_left length nonneg
  rw [residual_iff G w α nonneg paid actual fits, ← thresholdDemands_eq_of_unit G w paid unit]
  exact ⟨fun round => ⟨nonneg, round⟩, fun residual => residual.round⟩

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open RationalEdgeDecomposition (originalWeight originalWeight_eq)
open RationalInstanceEdgeFactor (least least_valid least_le_of_factor emptyCutAccepted emptyCutAccepted_zero)

/-- Store only actual arcs of original weight at least one in the paid mask. -/
def unitArcs {n : ℕ} (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  (arcSet A).filter fun e => 1 ≤ originalWeight A w e

def unitResidual {n : ℕ} (A : Adjacency n) (w : Weights n) : Adjacency n :=
  HeavyResidualSurplusQuota.remove A (unitArcs A w)

private theorem graph_unitResidual {n : ℕ} (A : Adjacency n) (w : Weights n) :
    graph (unitResidual A w) = edgeDeletedGraph (graph A) (unitArcs A w) := by
  ext s t
  change (unitResidual A w)[s.val][t.val] = true ↔ A[s.val][t.val] = true ∧ (s,t) ∉ unitArcs A w
  simp [unitResidual, HeavyResidualSurplusQuota.remove]

private theorem unitArcs_actual {n : ℕ} (A : Adjacency n) (w : Weights n) :
    unitArcs A w ⊆ graphEdges (graph A) := by
  rw [← arcSet_value]
  exact Finset.filter_subset _ _

private theorem unitArcs_weight {n : ℕ} (A : Adjacency n) (w : Weights n) {e : Edge n}
    (member : e ∈ unitArcs A w) : 1 ≤ weights w e := by
  have h := (Finset.mem_filter.mp member).2
  have cast : (1 : ℝ≥0) ≤ (originalWeight A w e : ℝ≥0) := by exact_mod_cast h
  rwa [originalWeight_eq, actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp
    (unitArcs_actual A w member))] at cast

/-- For every positive integer candidate, delete unit arcs before the exact
factor check. The original empty-cut test separately resolves factor zero. -/
def evaluate {n : ℕ} (A : Adjacency n) (w : Weights n) : ℕ :=
  if emptyCutAccepted A w then 0
  else max 1 (RationalCheckedReplacementFactor.evaluate (unitResidual A w) w)

theorem evaluate_eq {n : ℕ} (A : Adjacency n) (w : Weights n) : evaluate A w = least A w := by
  unfold evaluate
  split
  · rename_i accepted
    exact ((emptyCutAccepted_zero A w).mp accepted).symm
  · rename_i notAccepted
    rw [RationalCheckedReplacementFactor.evaluate_eq]
    have positive : 1 ≤ least A w := Nat.one_le_iff_ne_zero.mpr fun h =>
      notAccepted ((emptyCutAccepted_zero A w).mpr h)
    have residual (a : ℝ) (ha : 1 ≤ a) :
        HasEdgeRoundingFactor (graph A) (weights w) a ↔
          HasEdgeRoundingFactor (graph (unitResidual A w)) (weights w) a := by
      rw [graph_unitResidual]
      exact thresholdResidual_iff _ _ a ha _ (unitArcs_actual A w) (fun _ => unitArcs_weight A w)
    apply le_antisymm
    · apply max_le positive
      exact least_le_of_factor _ w _ ((residual _ (by exact_mod_cast positive)).mp (least_valid A w))
    · apply least_le_of_factor A w _
      apply (residual _ (by exact_mod_cast (le_max_left 1 (least (unitResidual A w) w)))).mpr
      have bound := least_valid (unitResidual A w) w
      refine ⟨by positivity, fun c => ?_⟩
      obtain ⟨X, actual, cut, cost⟩ := bound.round c
      exact ⟨X, actual, cut, cost.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (le_max_right _ _)) (NNReal.coe_nonneg _))⟩

end DirectedFlowCutGap.PaidOriginalDemandFactor
