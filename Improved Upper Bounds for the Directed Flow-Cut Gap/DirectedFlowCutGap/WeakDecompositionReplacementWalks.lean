import DirectedFlowCutGap.WeakDecompositionPositiveArcCount
import DirectedFlowCutGap.WeakDecompositionWeightBudget

/-! A subgraph with short replacement walks transfers its smaller uniform
family to the original graph at the original exact factor times the stretch. -/
namespace DirectedFlowCutGap.EdgeReplacementWalks

noncomputable section
open scoped NNReal ENNReal BigOperators

structure Subgraph {V : Type*} (G : Digraph V) (w : V × V → ℝ≥0) (stretch : ℝ≥0) where
  graph : Digraph V
  contained : ∀ a b, graph.Adj a b → G.Adj a b
  route : ∀ e : V × V, G.Adj e.1 e.2 → DirectedWalk graph e.1 e.2
  route_weight : ∀ e h, (route e h).edgeWeight w ≤ stretch*w e

namespace Subgraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : Digraph V} {w : V × V → ℝ≥0} {stretch : ℝ≥0}
variable (P : Subgraph G w stretch)

omit [DecidableEq V] in
theorem total_le : totalEdgeWeight P.graph w ≤ totalEdgeWeight G w := by
  apply Finset.sum_le_sum_of_subset
  intro e arc
  exact (mem_graphEdges G e).mpr (P.contained _ _ ((mem_graphEdges P.graph e).mp arc))

omit [Fintype V] [DecidableEq V] in
private theorem embedded_weight {s t : V} (q : DirectedWalk P.graph s t) :
    (q.changeGraph P.contained).edgeWeight w=q.edgeWeight w := by
  induction q with
  | refl => rfl
  | cons e q ih => simp only [DirectedWalk.changeGraph,DirectedWalk.edgeWeight,ih]

omit [Fintype V] in
theorem threshold_subset : edgeThresholdDemands G w ⊆ edgeThresholdDemands P.graph w := by
  rintro ⟨s,t⟩ demand
  change (1 : ℝ≥0∞) ≤ edgeDistance G w s t at demand
  change (1 : ℝ≥0∞) ≤ edgeDistance P.graph w s t
  rw [le_edgeDistance_iff_all_walks] at demand ⊢
  intro q
  simpa only [P.embedded_weight] using demand (q.changeGraph P.contained)

def pullback (Y : Finset (V × V)) : Finset (V × V) := by
  classical
  exact (graphEdges G).filter fun e =>
    ∃ h : G.Adj e.1 e.2, ∃ f ∈ (P.route e h).edges, f ∈ Y

theorem mem_pullback (Y : Finset (V × V)) (e : V × V) :
    e ∈ P.pullback Y ↔ ∃ h : G.Adj e.1 e.2, ∃ f ∈ (P.route e h).edges, f ∈ Y := by
  classical
  rw [pullback,Finset.mem_filter,mem_graphEdges]
  exact ⟨And.right,fun h => ⟨h.choose,h⟩⟩

theorem pullback_subset (Y : Finset (V × V)) : P.pullback Y ⊆ graphEdges G := by
  intro e hit
  exact (mem_graphEdges G e).mpr ((P.mem_pullback Y e).mp hit).choose

private def survivingRoute (Y : Finset (V × V)) {s t : V} (q : DirectedWalk P.graph s t)
    (clean : ∀ e ∈ q.edges, e ∉ Y) : DirectedWalk (edgeDeletedGraph P.graph Y) s t :=
  let contained : q.edges ⊆ graphEdges P.graph \ Y := fun e h =>
    Finset.mem_sdiff.mpr ⟨(mem_graphEdges P.graph e).mpr (q.edge_adj h),clean e h⟩
  DirectedWalk.changeGraph (G:=restrictEdges P.graph (graphEdges P.graph \ Y)) (H:=edgeDeletedGraph P.graph Y)
    (fun _ _ h => ⟨h.1,(Finset.mem_sdiff.mp h.2).2⟩) (q.restrictTo _ contained)

private def replaceDeleted (Y : Finset (V × V)) {s t : V}
    (q : DirectedWalk (edgeDeletedGraph G (P.pullback Y)) s t) :
    DirectedWalk (edgeDeletedGraph P.graph Y) s t := by
  induction q with
  | refl => exact .refl _
  | @cons a b t e q ih =>
    let walk := P.route (a,b) e.1
    have clean : ∀ f ∈ walk.edges, f ∉ Y := by
      intro f hf inCut
      exact e.2 ((P.mem_pullback Y (a,b)).mpr ⟨e.1,f,hf,inCut⟩)
    exact (P.survivingRoute Y walk clean).append ih

theorem pullback_cut (Y : Finset (V × V))
    (cut : IsIntegralEdgeCut P.graph Y (edgeThresholdDemands P.graph w)) :
    IsIntegralEdgeCut G (P.pullback Y) (edgeThresholdDemands G w) := by
  intro s t demand
  apply (edgeCutsPair_iff_no_deleted_walk G (P.pullback Y) s t).mpr
  intro ⟨q⟩
  exact (edgeCutsPair_iff_no_deleted_walk P.graph Y s t).mp (cut s t (P.threshold_subset demand))
    ⟨P.replaceDeleted Y q⟩

theorem pullback_marginal {T : ℕ} (Y : Fin T → Finset (V × V)) {α : ℝ} (nonneg : 0≤α)
    (marginal : ∀ e, ((Finset.univ.filter fun i => e∈Y i).card : ℝ)/(T : ℝ) ≤ 8*α*(w e : ℝ))
    (e : V × V) :
    ((Finset.univ.filter fun i => e∈P.pullback (Y i)).card : ℝ)/(T : ℝ) ≤
      8*α*(stretch : ℝ)*(w e : ℝ) := by
  classical
  let hits (f : V × V) := Finset.univ.filter fun i => f ∈ Y i
  let reaches := Finset.univ.filter fun i => e ∈ P.pullback (Y i)
  by_cases arc : G.Adj e.1 e.2
  · let q := P.route e arc
    have subset : reaches ⊆ q.edges.biUnion hits := by
      intro i hi
      obtain ⟨proof,f,hf,selected⟩ := (P.mem_pullback (Y i) e).mp (Finset.mem_filter.mp hi).2
      exact Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_filter.mpr ⟨Finset.mem_univ i,selected⟩⟩
    have card : reaches.card ≤ ∑ f ∈ q.edges, (hits f).card :=
      (Finset.card_le_card subset).trans Finset.card_biUnion_le
    have cast : (reaches.card : ℝ) ≤ ∑ f ∈ q.edges, ((hits f).card : ℝ) := by exact_mod_cast card
    have pathCost : (∑ f ∈ q.edges, (w f : ℝ)) ≤ (stretch : ℝ)*(w e : ℝ) := by
      exact_mod_cast (q.sum_edges_le_edgeWeight w).trans (P.route_weight e arc)
    change (reaches.card : ℝ)/(T : ℝ) ≤ _
    calc
      _ ≤ (∑ f ∈ q.edges, ((hits f).card : ℝ))/(T : ℝ) :=
        div_le_div_of_nonneg_right cast (Nat.cast_nonneg _)
      _ = ∑ f ∈ q.edges, ((hits f).card : ℝ)/(T : ℝ) := Finset.sum_div ..
      _ ≤ ∑ f ∈ q.edges, 8*α*(w f : ℝ) := Finset.sum_le_sum (fun f _ => marginal f)
      _ = 8*α*(∑ f ∈ q.edges, (w f : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ 8*α*((stretch : ℝ)*(w e : ℝ)) := mul_le_mul_of_nonneg_left pathCost (by positivity)
      _ = _ := by ring
  · have none : reaches=∅ := by
      ext i
      constructor
      · intro hi
        exact (arc ((P.mem_pullback (Y i) e).mp (Finset.mem_filter.mp hi).2).choose).elim
      · intro impossible
        exact (Finset.notMem_empty i impossible).elim
    change (reaches.card : ℝ)/(T : ℝ) ≤ _
    rw [none,Finset.card_empty,Nat.cast_zero,zero_div]
    positivity

end Subgraph
end
end DirectedFlowCutGap.EdgeReplacementWalks

namespace DirectedFlowCutGap.ExactFlowCutGap

noncomputable section
open scoped NNReal BigOperators
open WeakDecomposition

private theorem replacementHorizon_mono {n k l : ℕ} (hn : 0<n) (scale : k≤l)
    {W U : ℝ≥0} (weight : W≤U) {α β : ℝ} (nonneg : 0≤α) (factor : α≤β) :
    smallMassHorizon n k W α ≤ smallMassHorizon n l U β := by
  have nodes : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have square : 1 ≤ (n : ℝ)^2 := by
    calc
      _ = (1 : ℝ)^2 := by norm_num
      _ ≤ _ := by gcongr
  have arg : (1 : ℝ) ≤ 4*α*k*W+(n : ℝ)^2 := square.trans (le_add_of_nonneg_left (by positivity))
  have inside : 4*α*(k : ℝ)*(W : ℝ)+(n : ℝ)^2 ≤ 4*β*(l : ℝ)*(U : ℝ)+(n : ℝ)^2 := by
    have betaNonneg := nonneg.trans factor
    have weightR := NNReal.coe_le_coe.mpr weight
    have scaleR : (k : ℝ) ≤ l := by exact_mod_cast scale
    gcongr
  have hr : (k : ℝ) ≤ l := by exact_mod_cast scale
  unfold smallMassHorizon
  apply Nat.add_le_add_right
  apply Nat.ceil_mono
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num))
    (Real.log_nonneg arg))
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (lt_of_lt_of_le zero_lt_one arg) inside) (by positivity)

theorem edge_uniform_of_short_replacements {n k : ℕ} (hn : 0<n) (hk : 0<k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (stretch : ℝ≥0)
    (P : EdgeReplacementWalks.Subgraph G w stretch) (arcs : (positiveArcs P.graph w).card ≤ k) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0<T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 8*α*(stretch : ℝ)*(w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let projected := totalEdgeWeight P.graph w
  let α : ℝ := efg n W
  let β : ℝ := efg n projected
  let scale := max 1 (positiveArcs P.graph w).card
  let T := smallMassHorizon n scale projected β
  have alpha : β≤α := by
    change (efg n projected : ℝ) ≤ (efg n W : ℝ)
    exact_mod_cast efg_mono_weight hn P.total_le
  have scale_le : scale≤k := max_le hk arcs
  obtain ⟨Y,valid,marginal⟩ := edge_uniform_at_original_positive_arc_count hn P.graph w
  have positive : 0<T := Nat.zero_lt_succ _
  have all_valid (i : Fin T) : Y i∈(familyLaw positive Y).support := by
    unfold familyLaw
    exact (PMF.mem_support_map_iff Y _ _).mpr ⟨i,by simp,rfl⟩
  refine ⟨T,replacementHorizon_mono hn scale_le P.total_le (Nat.cast_nonneg _) alpha,positive,
    fun i => P.pullback (Y i),fun i => ⟨P.pullback_subset _,P.pullback_cut _ (valid _ (all_valid i)).2⟩,?_⟩
  apply P.pullback_marginal Y (Nat.cast_nonneg _)
  intro e
  have bound := marginal e
  rw [familyLaw_marginal] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left alpha (by norm_num)) (w e).coe_nonneg)

end
end DirectedFlowCutGap.ExactFlowCutGap
