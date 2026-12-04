import DirectedFlowCutGap.RationalGreedyReplacementSubgraph
import DirectedFlowCutGap.RationalInstanceEdgeFactor

/-! Push each original arc's price onto its checked replacement edges.
The total weighted price does not increase under this transformation. -/
namespace DirectedFlowCutGap.RationalCheckedReplacementFactor

open scoped NNReal ENNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalExactEdgeOracle (Edge)
open RationalCheckedReplacementRoutes

variable {n : Nat}

private def routeEdges (H : Adjacency n) (w : Weights n) (e : Edge n) : Finset (Edge n) :=
  ((shortRoute H w e).map List.toFinset).getD ∅

private theorem routeEdges_bound (A H : Adjacency n) (w : Weights n)
    (checked : accepts A H w = true) {e : Edge n} (actual : e ∈ graphEdges (graph A)) :
    routeEdges H w e ⊆ graphEdges (graph H) ∧
    (∑ f ∈ routeEdges H w e, weights w f) ≤ weights w e := by
  obtain ⟨es,found⟩ := (accepts_sound A H w checked).2 e actual
  obtain ⟨p,uses,weight⟩ := shortRoute_sound H w e found
  have support : routeEdges H w e = p.edges := by simp [routeEdges,found,uses]
  rw [support]
  exact ⟨p.edges_subset_graphEdges,weight⟩

private theorem lift_iff_hit (A H : Adjacency n) (w : Weights n) (Y : Finset (Edge n))
    (e : Edge n) : e ∈ liftCut A H w Y ↔ e ∈ graphEdges (graph A) ∧
      ∃ f ∈ routeEdges H w e, f ∈ Y := by
  rw [mem_liftCut]
  rcases found : shortRoute H w e with _ | es <;> simp [routeEdges,found]

private noncomputable def priceOnRoutes (A H : Adjacency n) (w : Weights n) (c : Edge n → ℝ≥0) (f : Edge n) : ℝ≥0 :=
  ∑ e ∈ graphEdges (graph A), if f ∈ routeEdges H w e then c e else 0

private theorem lifted_cost_le (A H : Adjacency n) (w : Weights n) (c : Edge n → ℝ≥0)
    (Y : Finset (Edge n)) (actualY : Y ⊆ graphEdges (graph H)) :
    edgeCutCost (graph A) c (liftCut A H w Y) ≤ edgeCutCost (graph H) (priceOnRoutes A H w c) Y := by
  have included : liftCut A H w Y ⊆ graphEdges (graph A) := fun e hit => ((lift_iff_hit A H w Y e).mp hit).1
  rw [edgeCutCost_eq_sum_of_subset _ _ included,edgeCutCost_eq_sum_of_subset _ _ actualY]
  unfold priceOnRoutes
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ e ∈ liftCut A H w Y, ∑ f ∈ Y, if f ∈ routeEdges H w e then c e else 0 := by
      apply Finset.sum_le_sum
      intro e hit
      obtain ⟨_, f, onRoute, selected⟩ := (lift_iff_hit A H w Y e).mp hit
      simpa only [ite_eq_left onRoute] using (Finset.single_le_sum (s := Y)
        (f := fun f => if f ∈ routeEdges H w e then c e else 0) (fun _ _ => zero_le) selected)
    _ ≤ _ := Finset.sum_le_sum_of_subset included

private theorem lifted_weight_le (A H : Adjacency n) (w : Weights n) (c : Edge n → ℝ≥0)
    (checked : accepts A H w = true) :
    weightedEdgeCost (graph H) (priceOnRoutes A H w c) (weights w) ≤ weightedEdgeCost (graph A) c (weights w) := by
  unfold weightedEdgeCost priceOnRoutes
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e actual
  obtain ⟨contained,bound⟩ := routeEdges_bound A H w checked actual
  calc
    _ = ∑ f ∈ graphEdges (graph H), if f ∈ routeEdges H w e then c e * weights w f else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      split <;> simp_all
    _ = ∑ f ∈ routeEdges H w e, c e * weights w f := by
      rw [← Finset.sum_filter]
      have filter : (graphEdges (graph H)).filter (fun f => f ∈ routeEdges H w e) = routeEdges H w e :=
        Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr contained)
      rw [filter]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      gcongr

/-- A checked replacement graph transfers every nonnegative priced bound at its exact factor. -/
theorem factor_of_replacement (A H : Adjacency n) (w : Weights n) (α : ℝ)
    (checked : accepts A H w = true) (h : HasEdgeRoundingFactor (graph H) (weights w) α) :
    HasEdgeRoundingFactor (graph A) (weights w) α := by
  refine ⟨h.nonneg,fun c => ?_⟩
  obtain ⟨Y,actual,valid,price⟩ := h.round (priceOnRoutes A H w c)
  have good : RationalEdgeDecomposition.Good H w Y :=
    ⟨actual,fun s t demand => valid s t ((demands_iff H w _).mp demand)⟩
  have lifted := liftCut_good A H w Y checked good
  refine ⟨liftCut A H w Y,lifted.1,fun s t demand => lifted.2 s t ((demands_iff A w _).mpr demand),?_⟩
  exact (NNReal.coe_le_coe.mpr (lifted_cost_le A H w c Y actual)).trans
    (price.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (lifted_weight_le A H w c checked)) h.nonneg))

theorem factor_iff (A H : Adjacency n) (w : Weights n) (α : ℝ)
    (checked : accepts A H w = true)
    (distance : ∀ s t, edgeDistance (graph H) (weights w) s t = edgeDistance (graph A) (weights w) s t) :
    HasEdgeRoundingFactor (graph H) (weights w) α ↔ HasEdgeRoundingFactor (graph A) (weights w) α := by
  refine ⟨factor_of_replacement A H w α checked,fun h => ⟨h.nonneg,fun c => ?_⟩⟩
  let G := graph A
  let K := graph H
  let W := weights w
  let cost (e : Edge n) : ℝ≥0 := if e ∈ graphEdges K then c e else 0
  have contained : graphEdges K ⊆ graphEdges G := (accepts_sound A H w checked).1
  obtain ⟨X,actual,valid,withPrice⟩ := h.round cost
  let chosen := X ∩ graphEdges K
  have chosenActual : chosen ⊆ graphEdges K := Finset.inter_subset_right
  have validCut : IsIntegralEdgeCut K chosen (edgeThresholdDemands K W) := by
    intro s t far p
    have originalFar : (s,t) ∈ edgeThresholdDemands G W := by
      change (1 : ℝ≥0∞) ≤ edgeDistance K W s t at far
      rw [distance] at far
      exact far
    let originalPath : SimplePath G s t := p.changeGraph fun i =>
      (mem_graphEdges G (p.edgeAt i)).mp (contained ((mem_graphEdges K (p.edgeAt i)).mpr (p.adjacent i)))
    obtain ⟨e,onPath,selected⟩ := valid s t originalFar originalPath
    exact ⟨e,onPath,Finset.mem_inter.mpr ⟨selected,p.edges_subset_graphEdges onPath⟩⟩
  have total : weightedEdgeCost G cost W = weightedEdgeCost K c W := by
    unfold weightedEdgeCost
    calc
      _ = ∑ e ∈ graphEdges K, cost e * W e := by
        symm
        exact Finset.sum_subset contained (fun e _ outside => by simp only [cost,ite_eq_right outside,zero_mul])
      _ = _ := Finset.sum_congr rfl (fun e inside => by simp only [cost,ite_eq_left inside])
  have cutPrice : edgeCutCost K c chosen = edgeCutCost G cost X := by
    rw [edgeCutCost_eq_sum_of_subset K c chosenActual,edgeCutCost_eq_sum_of_subset G cost actual]
    calc
      _ = ∑ e ∈ chosen, cost e := Finset.sum_congr rfl (fun e inside => by
        simp only [cost,ite_eq_left (chosenActual inside)])
      _ = _ := Finset.sum_subset Finset.inter_subset_left fun e inX outside => by
        have outsideK : e ∉ graphEdges K := fun inK => outside (Finset.mem_inter.mpr ⟨inX,inK⟩)
        simp only [cost,ite_eq_right outsideK]
  exact ⟨chosen,chosenActual,validCut,by rw [cutPrice,← total]; exact withPrice⟩

/-- Compute the exact factor on the automatically reduced graph. -/
def evaluate (A : Adjacency n) (w : Weights n) : Nat :=
  RationalDirectInstanceFactor.evaluate (RationalGreedyReplacementSubgraph.select A w) w

theorem evaluate_eq (A : Adjacency n) (w : Weights n) : evaluate A w = RationalInstanceEdgeFactor.least A w := by
  rw [evaluate,RationalDirectInstanceFactor.evaluate_eq]
  let H := RationalGreedyReplacementSubgraph.select A w
  have exactFactor (α : ℝ) := factor_iff A H w α (RationalGreedyReplacementSubgraph.select_accepted A w)
    (RationalGreedyReplacementSubgraph.select_spec A w).2
  apply le_antisymm
  · exact RationalInstanceEdgeFactor.least_le_of_factor H w _
      ((exactFactor _).mpr (RationalInstanceEdgeFactor.least_valid A w))
  · exact RationalInstanceEdgeFactor.least_le_of_factor A w _
      ((exactFactor _).mp (RationalInstanceEdgeFactor.least_valid H w))

end DirectedFlowCutGap.RationalCheckedReplacementFactor
