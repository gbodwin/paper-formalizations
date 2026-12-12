import DirectedFlowCutGap.TunedThinningFamily
import DirectedFlowCutGap.WeakDecompositionDemandPathHorizon

/-! Paid heavy arcs and demand-path retention can reduce the support used by
the tuned horizon while the precision and marginal use the original budget. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal
open WeakDecomposition

private abbrev Edge (n : ℕ) := Fin n × Fin n

noncomputable def tunedDemandResidual {n : ℕ} (G : Digraph (Fin n)) (w : Edge n → ℝ≥0) : Digraph (Fin n) :=
  let paid := heavyEdges G w (40*(efg n (totalEdgeWeight G w) : ℝ))
  let residual := edgeDeletedGraph G paid
  restrictEdges residual (demandPathEdges residual (edgeThresholdDemands G w))

theorem tunedDemandResidual_subset {n : ℕ} (G : Digraph (Fin n)) (w : Edge n → ℝ≥0) :
    graphEdges (tunedDemandResidual G w) ⊆ graphEdges G := by
  intro e present
  exact (mem_graphEdges G e).mpr ((mem_graphEdges _ e).mp present).1.1

noncomputable def tunedDemandMultiplier {n : ℕ} (G : Digraph (Fin n)) (w : Edge n → ℝ≥0) : ℕ :=
  thinningCountMultiplier n (totalEdgeWeight G w) (positiveArcs (tunedDemandResidual G w) w).card

theorem tunedDemandMultiplier_le {n : ℕ} (G : Digraph (Fin n)) (w : Edge n → ℝ≥0) :
    let W := totalEdgeWeight G w
    let a : ℝ := efg n W
    (tunedDemandMultiplier G w : ℝ) ≤
      2+ (2*((positiveArcs (tunedDemandResidual G w) w).card : ℝ))/(a^2*(W : ℝ)) :=
  thinningCountMultiplier_le n (totalEdgeWeight G w) (positiveArcs (tunedDemandResidual G w) w).card

theorem tunedDemandMultiplier_le_positive {n : ℕ} (G : Digraph (Fin n)) (w : Edge n → ℝ≥0) :
    tunedDemandMultiplier G w ≤ positiveThinningMultiplier G w := by
  apply thinningCountMultiplier_mono
  apply Finset.card_le_card
  intro e present
  obtain ⟨actual,positive⟩ := Finset.mem_filter.mp present
  exact Finset.mem_filter.mpr ⟨tunedDemandResidual_subset G w actual,positive⟩

theorem tunedDemandMultiplier_eq_one_of_paid_cut {n : ℕ} (G : Digraph (Fin n)) (w : Edge n → ℝ≥0)
    (valid : IsIntegralEdgeCut G (heavyEdges G w (40*(efg n (totalEdgeWeight G w) : ℝ)))
      (edgeThresholdDemands G w)) :
    tunedDemandMultiplier G w = 1 := by
  classical
  let paid := heavyEdges G w (40*(efg n (totalEdgeWeight G w) : ℝ))
  let H := tunedDemandResidual G w
  have empty : positiveArcs H w = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e member
    have actual := (Finset.mem_filter.mp member).1
    have kept := (mem_graphEdges H e).mp actual |>.2
    change e ∈ demandPathEdges (edgeDeletedGraph G paid) (edgeThresholdDemands G w) at kept
    simp only [demandPathEdges,Finset.mem_filter] at kept
    obtain ⟨_,s,t,demand,p,_⟩ := kept
    obtain ⟨hit,onPath,chosen⟩ := valid s t demand p.forgetEdgeDeletion
    exact p.forgetEdgeDeletion_avoids hit onPath chosen
  change thinningCountMultiplier n (totalEdgeWeight G w) (positiveArcs H w).card = 1
  simp [empty,thinningCountMultiplier]

theorem lift_tuned_demand_family_on {n T : ℕ} (G : Digraph (Fin n))
    (w : Edge n → ℝ≥0) (horizon : 0 < T)
    (kept : Finset (Edge n))
    (covers : let R := edgeDeletedGraph G (heavyEdges G w (40 * (efg n (totalEdgeWeight G w) : ℝ)))
      ∀ s t, (s, t) ∈ edgeThresholdDemands G w → ∀ p : SimplePath R s t, p.edges ⊆ kept)
    (Y : Fin T → Finset (Edge n))
    (valid : let R := edgeDeletedGraph G (heavyEdges G w (40 * (efg n (totalEdgeWeight G w) : ℝ)))
      let H := restrictEdges R kept
      ∀ i, Y i ⊆ graphEdges H ∧ IsIntegralEdgeCut H (Y i) (edgeThresholdDemands H w))
    (marginal : ∀ e, ((Finset.univ.filter fun i => e ∈ Y i).card : ℝ) / (T : ℝ) ≤
      40 * (efg n (totalEdgeWeight G w) : ℝ) * (w e : ℝ)) :
    ∃ X : Fin T → Finset (Edge n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40 * (efg n (totalEdgeWeight G w) : ℝ) * (w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let a : ℝ := efg n W
  let paid := heavyEdges G w (40*a)
  let R := edgeDeletedGraph G paid
  let D := edgeThresholdDemands G w
  let H := restrictEdges R kept
  have subset : graphEdges H ⊆ graphEdges G := by
    intro e included
    exact (mem_graphEdges G e).mpr ((mem_graphEdges H e).mp included).1.1
  refine ⟨fun i => Y i ∪ paid, ?_, ?_⟩
  · intro i
    refine ⟨Finset.union_subset ((valid i).1.trans subset)
      (fun e present => ((mem_heavyEdges G w (40*a) e).mp present).1),?_⟩
    intro s t demand p
    by_cases hit : ∃ e ∈ p.edges, e ∈ paid
    · obtain ⟨e,onPath,chosen⟩ := hit
      exact ⟨e,onPath,Finset.mem_union_right _ chosen⟩
    · have avoids : p.EdgeAvoids paid := fun e onPath chosen => hit ⟨e,onPath,chosen⟩
      let residual := p.liftEdgeAvoiding paid avoids
      let retained := residual.restrictTo kept (covers s t demand residual)
      have retainedDemand : (s,t) ∈ edgeThresholdDemands H w := by
        apply (coe_le_edgeDistance_iff _ _ _ _ 1).mpr
        intro path
        change SimplePath (restrictEdges R kept) s t at path
        exact (coe_le_edgeDistance_iff G w s t 1).mp demand path.forgetRestriction.forgetEdgeDeletion
      obtain ⟨e,onPath,chosen⟩ := (valid i).2 s t retainedDemand (show SimplePath H s t from retained)
      exact ⟨e,onPath,Finset.mem_union_left _ chosen⟩
  · intro e
    by_cases chosen : e ∈ paid
    · have count : (Finset.univ.filter fun i : Fin T => e ∈ Y i ∪ paid).card ≤ T :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      have unit : ((Finset.univ.filter fun i : Fin T => e ∈ Y i ∪ paid).card : ℝ)/(T : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr horizon)).mpr (by exact_mod_cast count)
      exact unit.trans ((mem_heavyEdges G w (40*a) e).mp chosen).2
    · simpa only [Finset.mem_union,chosen,or_false] using marginal e

theorem lift_tuned_demand_family {n T : ℕ} (G : Digraph (Fin n))
    (w : Edge n → ℝ≥0) (horizon : 0 < T)
    (Y : Fin T → Finset (Edge n))
    (valid : ∀ i, Y i ⊆ graphEdges (tunedDemandResidual G w) ∧
      IsIntegralEdgeCut (tunedDemandResidual G w) (Y i)
        (edgeThresholdDemands (tunedDemandResidual G w) w))
    (marginal : ∀ e, ((Finset.univ.filter fun i => e ∈ Y i).card : ℝ) / (T : ℝ) ≤
      40 * (efg n (totalEdgeWeight G w) : ℝ) * (w e : ℝ)) :
    ∃ X : Fin T → Finset (Edge n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40 * (efg n (totalEdgeWeight G w) : ℝ) * (w e : ℝ) :=
  lift_tuned_demand_family_on G w horizon _ (fun _ _ demand p =>
    SimplePath.edges_subset_demandPathEdges p demand) Y valid marginal

theorem edge_uniform_tuned_retained_demands {n : ℕ} (vertices : 2 ≤ n) (G : Digraph (Fin n))
    (w : Edge n → ℝ≥0) :
    let W := totalEdgeWeight G w
    let T := factorScaledEdgeHorizon n (tunedDemandMultiplier G w) W
    ∃ X : Fin T → Finset (Edge n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40*(efg n W : ℝ)*(w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let a : ℝ := efg n W
  let m := tunedDemandMultiplier G w
  let T := factorScaledEdgeHorizon n m W
  by_cases small : W < 1
  · refine ⟨fun _ => ∅,fun _ => ⟨Finset.empty_subset _,TinyEdgePreprocessing.empty_cut_of_total_lt_one G w small⟩,?_⟩
    intro e
    simp
    positivity
  let H := tunedDemandResidual G w
  have subset := tunedDemandResidual_subset G w
  have weightBound : totalEdgeWeight H w ≤ W := Finset.sum_le_sum_of_subset subset
  have positive : 0 < m := thinningCountMultiplier_pos n W (positiveArcs H w).card
  have covers := thinningCountMultiplier_covers vertices W (le_of_not_gt small) (positiveArcs H w).card
  obtain ⟨Y,valid,marginal⟩ := edge_uniform_of_positive_thinning_budget_atMost vertices positive H w
    (le_of_not_gt small) weightBound covers
  exact lift_tuned_demand_family G w (factorScaledEdgeHorizon_pos n m W) Y valid marginal

end DirectedFlowCutGap.ExactFlowCutGap
