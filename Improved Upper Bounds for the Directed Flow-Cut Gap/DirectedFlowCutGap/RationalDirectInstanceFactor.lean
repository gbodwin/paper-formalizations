import DirectedFlowCutGap.DirectDemandFactor
import DirectedFlowCutGap.RationalInstanceEdgeFactor

/-! Recognize instances whose exact factor follows from the compulsory
threshold-demand arcs, without enumerating feasible cuts or prices. -/
namespace DirectedFlowCutGap.RationalDirectInstanceFactor

open scoped NNReal ENNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands demands_iff)
open RationalExactEdgeOracle (Edge)
open RationalInstanceEdgeFactor (least least_le_of_factor emptyCutAccepted_iff emptyCutAccepted_zero)

variable {n : Nat}

private theorem weight_at_least_one (A : Adjacency n) (w : Weights n) {e : Edge n}
    (forced : e ∈ DirectDemandCut.forced A (demands A w)) : 1 ≤ weights w e := by
  rcases e with ⟨s,t⟩
  obtain ⟨_,listed,distinct⟩ := Finset.mem_filter.mp forced
  have adjacent := (mem_graphEdges _ _).mp (DirectDemandCut.forced_subset_actual A _ forced)
  have far := (demands_iff A w _).mp listed
  have step := edgeDistance_le_weight (weights w) (SimplePath.edge adjacent distinct)
  have bound : (1 : ℝ≥0∞) ≤ (weights w (s,t) : ℝ≥0∞) := by
    have pathWeight : (SimplePath.edge adjacent distinct).edgeWeight (weights w) = weights w (s,t) := by
      rw [SimplePath.edgeWeight,SimplePath.edge_edges,Finset.sum_singleton]
    rw [pathWeight] at step
    exact far.trans step
  exact ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_one] using bound)

/-- The compulsory cut determines the least integer factor when it
already separates every threshold demand. -/
theorem least_eq_of_single (A : Adjacency n) (w : Weights n) {X : Finset (Edge n)}
    (chosen : DirectDemandFactor.single A w = some X) : least A w = if X = ∅ then 0 else 1 := by
  let G := graph A
  let W := weights w
  have ⟨forced,valid⟩ := (DirectDemandCut.select_some_iff A (demands A w) X).mp chosen
  have cut : IsIntegralEdgeCut G X (edgeThresholdDemands G W) :=
    fun s t far => valid s t ((demands_iff A w _).mpr far)
  by_cases empty : X = ∅
  · simp only [empty,ite_eq_left]
    exact (emptyCutAccepted_zero A w).mp ((emptyCutAccepted_iff A w).mpr (empty ▸ cut))
  · simp only [ite_eq_right empty]
    apply le_antisymm
    · apply least_le_of_factor A w 1
      have factor : HasEdgeRoundingFactor G W (1 : ℝ) := by
        have actual : X ⊆ graphEdges G := forced.symm ▸ DirectDemandCut.forced_subset_actual A _
        refine ⟨zero_le_one,fun c => ⟨X,actual,cut,?_⟩⟩
        rw [one_mul,edgeCutCost_eq_sum_of_subset _ _ actual,NNReal.coe_le_coe]
        unfold weightedEdgeCost
        calc
          (∑ e ∈ X, c e) ≤ ∑ e ∈ X, c e * W e := Finset.sum_le_sum fun e member => by
            simpa only [mul_one] using mul_le_mul_right (weight_at_least_one A w (forced ▸ member)) (c e)
          _ ≤ _ := Finset.sum_le_sum_of_subset actual
      simpa using factor
    · apply Nat.one_le_iff_ne_zero.mpr
      intro zero
      have emptyCut := (emptyCutAccepted_iff A w).mp ((emptyCutAccepted_zero A w).mpr zero)
      have separates : IsIntegralEdgeCut G ∅ {e | e ∈ demands A w} :=
        fun s t listed => emptyCut s t ((demands_iff A w _).mp listed)
      exact empty (Finset.subset_empty.mp (forced.symm ▸ DirectDemandCut.forced_subset_cut separates))

/-- Return the exact factor on the compulsory-cut class and decline other inputs. -/
def recognize (A : Adjacency n) (w : Weights n) : Option Nat :=
  (DirectDemandFactor.single A w).map (fun X => if X = ∅ then 0 else 1)

theorem recognize_eq (A : Adjacency n) (w : Weights n) {factor : Nat}
    (accepted : recognize A w = some factor) : factor = least A w := by
  obtain ⟨X,chosen,rfl⟩ := Option.map_eq_some_iff.mp accepted
  exact (least_eq_of_single A w chosen).symm

/-- Use the recognized factor when available and the exact finite search otherwise. -/
def evaluate (A : Adjacency n) (w : Weights n) : Nat :=
  match recognize A w with
  | some k => k
  | none => RationalInstanceEdgeFactor.leastSupported A w

theorem evaluate_eq (A : Adjacency n) (w : Weights n) : evaluate A w = least A w := by
  unfold evaluate
  split
  · exact recognize_eq A w ‹_›
  · exact RationalInstanceEdgeFactor.leastSupported_eq A w

end DirectedFlowCutGap.RationalDirectInstanceFactor
