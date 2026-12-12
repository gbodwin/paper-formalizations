import DirectedFlowCutGap.ClippedQuadraticThinningFamily

/-! A surviving original demand path gives a lower bound on the clipped
quadratic mass, independently of the number of arcs elsewhere. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal

theorem clipped_mass_lower_of_path {ι : Type} {n : ℕ} {t : ℝ} (tNonneg : 0 ≤ t)
    (arcs path : Finset ι) (included : path ⊆ arcs) (q : ι → ℝ)
    (nonnegative : ∀ e ∈ arcs, 0 ≤ q e) (length : path.card ≤ n)
    (pathMass : 1 ≤ ∑ e ∈ path, q e) :
    t - (n : ℝ) * (t^2 / 4) ≤ ∑ e ∈ arcs, q e * min t (q e) := by
  have lower : (∑ e ∈ path, (t * q e - t^2 / 4)) ≤
      ∑ e ∈ path, q e * min t (q e) := by
    apply Finset.sum_le_sum
    intro e _
    rcases le_total t (q e) with above | below
    · rw [min_eq_left above]
      nlinarith [sq_nonneg t]
    · rw [min_eq_right below]
      nlinarith [sq_nonneg (q e - t/2)]
  have pathLower : t - (n : ℝ) * (t^2 / 4) ≤ ∑ e ∈ path, (t * q e - t^2 / 4) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have count : (path.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast length
    have mass := mul_le_mul_of_nonneg_left pathMass tNonneg
    have charged := mul_le_mul_of_nonneg_right count (show 0 ≤ t^2/4 by positivity)
    linarith
  exact (pathLower.trans lower).trans (Finset.sum_le_sum_of_subset_of_nonneg included
    (fun e present _ => mul_nonneg (nonnegative e present) (le_min tNonneg (nonnegative e present))))

theorem clipped_mass_ge_of_path {ι : Type} {n : ℕ} (positive : 0 < n)
    (arcs path : Finset ι) (included : path ⊆ arcs) (q : ι → ℝ)
    (nonnegative : ∀ e ∈ arcs, 0 ≤ q e) (length : path.card ≤ n)
    (pathMass : 1 ≤ ∑ e ∈ path, q e) :
    (1 : ℝ) / n ≤ ∑ e ∈ arcs, q e * min (2 / (n : ℝ)) (q e) := by
  have nPos : 0 < (n : ℝ) := Nat.cast_pos.mpr positive
  have identity : 2 / (n : ℝ) - (n : ℝ) * ((2 / (n : ℝ))^2/4) = 1/(n : ℝ) := by
    field_simp
    ring
  rw [← identity]
  exact clipped_mass_lower_of_path (by positivity) arcs path included q nonnegative length pathMass

theorem reweighted_path_clipped_mass {n k span : ℕ}
    (nPos : 0 < n) (kPos : 0 < k) (H : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {s t : Fin n} (demand : (s,t) ∈ edgeThresholdDemands H w) (p : SimplePath H s t)
    (shortEnough : (p.edges.filter fun e => 0 < budgetReweight k w e).card ≤ span)
    {threshold : ℝ} (tNonneg : 0 ≤ threshold) :
    let q := budgetReweight k w
    threshold - (span : ℝ) * (threshold^2/4) ≤
      ∑ e ∈ graphEdges H, (q e : ℝ) * min threshold (q e : ℝ) := by
  let q := budgetReweight k w
  have pathBound := (coe_le_edgeDistance_iff H q s t 1).mp
    (budgetReweight_demands nPos kPos H w demand) p
  let P := p.edges.filter fun e => 0 < q e
  have sumPositive : (∑ e ∈ P, q e) = p.edgeWeight q := by
    rw [SimplePath.edgeWeight]
    unfold P
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases pos : 0 < q e
    · rw [ite_eq_left pos]
    · have zero : q e = 0 := le_antisymm (le_of_not_gt pos) bot_le
      rw [ite_eq_right pos,zero]
  apply clipped_mass_lower_of_path tNonneg (graphEdges H) P
    (fun _ e => (mem_graphEdges H _).mpr (p.edge_adj ((Finset.mem_filter.mp e).1)))
    (fun e => (q e : ℝ)) (fun e _ => (q e).coe_nonneg) shortEnough
  rw [← sumPositive] at pathBound
  exact_mod_cast pathBound

theorem reweighted_excess_le {n k : ℕ} {W : ℝ≥0} (kPos : 0 < k) (H : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (weightBound : totalEdgeWeight H w ≤ W) :
    (totalEdgeWeight H (budgetReweight k w) : ℝ) - (W : ℝ) ≤ (W : ℝ) / (k : ℝ) := by
  let q := budgetReweight k w
  have kReal : (0 : ℝ) < k := Nat.cast_pos.mpr kPos
  have scaled := (budgetReweight_total k H w).trans
    (mul_le_mul_of_nonneg_left weightBound (zero_le : 0 ≤ budgetScale k))
  have real : (totalEdgeWeight H q : ℝ) ≤ (budgetScale k : ℝ) * (W : ℝ) := by
    exact_mod_cast scaled
  have scaleValue : (budgetScale k : ℝ) = 1 + (k : ℝ)⁻¹ := by
    unfold budgetScale
    push_cast
    field_simp
  rw [scaleValue] at real
  rw [div_eq_mul_inv]
  linarith

theorem path_mass_affords_clipping {n a multiplier span : ℕ} {W : ℝ≥0}
    (nPos : 0 < n) (aPos : 0 < a) (positive : 0 < multiplier) (spanPositive : 0 < span)
    (H : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (weightBound : totalEdgeWeight H w ≤ W)
    {s t : Fin n} (demand : (s,t) ∈ edgeThresholdDemands H w) (p : SimplePath H s t)
    (shortEnough : (p.edges.filter fun e => 0 < budgetReweight (a * multiplier) w e).card ≤ span)
    (budget : (W : ℝ) * (span : ℝ) ≤ 2 * ((a : ℝ) - 1) * ((a : ℝ) * (multiplier : ℝ))) :
    let q := budgetReweight (a * multiplier) w
    let t : ℝ := 2 / span
    (totalEdgeWeight H q : ℝ) - (W : ℝ) + t ≤
      2 * (a : ℝ) * (∑ e ∈ graphEdges H, (q e : ℝ) * min t (q e : ℝ)) := by
  let k := a * multiplier
  let q := budgetReweight k w
  have spanReal : (0 : ℝ) < span := Nat.cast_pos.mpr spanPositive
  have kPos : 0 < k := Nat.mul_pos aPos positive
  have kReal : (0 : ℝ) < k := Nat.cast_pos.mpr kPos
  have mass : (1 : ℝ) / span ≤ ∑ e ∈ graphEdges H, (q e : ℝ) * min (2/(span : ℝ)) (q e : ℝ) := by
    have identity : 2 / (span : ℝ) - (span : ℝ) * ((2 / (span : ℝ))^2/4) = 1/(span : ℝ) := by
      field_simp
      ring
    rw [← identity]
    exact reweighted_path_clipped_mass nPos kPos H w demand p shortEnough (by positivity)
  have excess := reweighted_excess_le kPos H w weightBound
  have room : (W : ℝ) / (k : ℝ) ≤ 2 * ((a : ℝ) - 1) / (span : ℝ) := by
    apply (div_le_div_iff₀ kReal spanReal).mpr
    simpa only [k,Nat.cast_mul,mul_assoc] using budget
  dsimp only
  have lower := mul_le_mul_of_nonneg_left mass (show 0 ≤ 2 * (a : ℝ) by positivity)
  calc
    _ ≤ 2 * ((a : ℝ) - 1) / (span : ℝ) + 2/(span : ℝ) :=
      add_le_add_left (excess.trans room) _
    _ = 2 * (a : ℝ) * (1/(span : ℝ)) := by ring
    _ ≤ _ := lower

theorem edge_uniform_tuned_retained_of_positive_path_mass {n multiplier span : ℕ}
    (vertices : 2 ≤ n) (spanPositive : 0 < span)
    (positive : 0 < multiplier) (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (short : let W := totalEdgeWeight G w
      let H := tunedDemandResidual G w
      let q := budgetReweight (efg n W * multiplier) w
      (∃ s t, (s,t) ∈ edgeThresholdDemands H w ∧ Nonempty (SimplePath H s t)) →
      ∃ s t, (s,t) ∈ edgeThresholdDemands H w ∧ ∃ p : SimplePath H s t,
        (p.edges.filter fun e => 0 < q e).card ≤ span)
    (budget : let W := totalEdgeWeight G w
      let a : ℝ := efg n W
      1 ≤ W → (W : ℝ) * (span : ℝ) ≤ 2 * (a - 1) * (a * (multiplier : ℝ))) :
    let W := totalEdgeWeight G w
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40 * (efg n W : ℝ) * (w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let a := efg n W
  let H := tunedDemandResidual G w
  let T := factorScaledEdgeHorizon n multiplier W
  have nPos : 0 < n := by omega
  have horizon : 0 < T := factorScaledEdgeHorizon_pos n multiplier W
  by_cases survives : ∃ s t, (s,t) ∈ edgeThresholdDemands H w ∧ Nonempty (SimplePath H s t)
  · have hasBudget : 1 ≤ W := by
      obtain ⟨s,t,demand,⟨p⟩⟩ := survives
      have pathBound := (coe_le_edgeDistance_iff H w s t 1).mp demand p
      have subset : p.edges ⊆ graphEdges G := fun e member =>
        tunedDemandResidual_subset G w ((mem_graphEdges H e).mpr (p.edge_adj member))
      exact pathBound.trans (Finset.sum_le_sum_of_subset subset)
    have aPos : 0 < a := efg_pos_of_big_budget vertices hasBudget
    have aLe : a ≤ n := (efg_le_path_length n W).trans (Nat.sub_le ..)
    have light (e : Fin n × Fin n) (present : e ∈ graphEdges H) : 40 * (a : ℝ) * (w e : ℝ) < 1 := by
      have arc := (mem_graphEdges H e).mp present
      change (G.Adj e.1 e.2 ∧ e ∉ heavyEdges G w (40 * (a : ℝ))) ∧ _ at arc
      exact lt_of_not_ge fun h => arc.1.2 ((mem_heavyEdges G w _ e).mpr
        ⟨(mem_graphEdges G e).mpr arc.1.1,h⟩)
    have weightBound : totalEdgeWeight H w ≤ W :=
      Finset.sum_le_sum_of_subset (tunedDemandResidual_subset G w)
    obtain ⟨s,t,demand,p,shortEnough⟩ := short survives
    have enough := path_mass_affords_clipping nPos aPos positive spanPositive H w
      weightBound demand p shortEnough (budget hasBudget)
    have cert := edge_factor_of_light_clipped_quadratic_mass (threshold := (2 : ℝ≥0) / span)
      vertices positive H w hasBudget light (fun _ => by push_cast; exact enough)
    obtain ⟨Y,valid,marginal⟩ := edge_uniform_of_certified_factor_scale_atMost
      nPos positive aPos aLe (by omega : a ≤ 5 * a) H w weightBound cert
    refine lift_tuned_demand_family G w horizon Y valid fun e => (marginal e).trans ?_
    change 8 * ((5*a : ℕ) : ℝ) * (w e : ℝ) ≤ 40 * (a : ℝ) * (w e : ℝ)
    push_cast
    ring_nf
    exact le_rfl
  · exact lift_tuned_demand_family G w horizon (fun _ => ∅)
      (fun _ => ⟨Finset.empty_subset _, fun s t demand p => (survives ⟨s,t,demand,⟨p⟩⟩).elim⟩)
      (fun e => by simp; positivity)

theorem edge_uniform_tuned_retained_of_short_path_mass {n multiplier span : ℕ}
    (vertices : 2 ≤ n) (spanPositive : 0 < span)
    (positive : 0 < multiplier) (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (short : let H := tunedDemandResidual G w
      (∃ s t, (s,t) ∈ edgeThresholdDemands H w ∧ Nonempty (SimplePath H s t)) →
      ∃ s t, (s,t) ∈ edgeThresholdDemands H w ∧ ∃ p : SimplePath H s t, p.edgeLength ≤ span)
    (budget : let W := totalEdgeWeight G w
      let a : ℝ := efg n W
      1 ≤ W → (W : ℝ) * (span : ℝ) ≤ 2 * (a - 1) * (a * (multiplier : ℝ))) :
    let W := totalEdgeWeight G w
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40 * (efg n W : ℝ) * (w e : ℝ) := by
  refine edge_uniform_tuned_retained_of_positive_path_mass vertices spanPositive positive G w ?_ budget
  dsimp only
  intro present
  obtain ⟨s,t,demand,p,length⟩ := short present
  refine ⟨s,t,demand,p,(Finset.card_filter_le _ _).trans ?_⟩
  rwa [p.card_edges]

theorem edge_uniform_tuned_retained_of_path_mass {n multiplier : ℕ} (vertices : 2 ≤ n)
    (positive : 0 < multiplier) (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (budget : let W := totalEdgeWeight G w
      let a : ℝ := efg n W
      1 ≤ W → (W : ℝ) * (n : ℝ) ≤ 2 * (a - 1) * (a * (multiplier : ℝ))) :
    let W := totalEdgeWeight G w
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40 * (efg n W : ℝ) * (w e : ℝ) := by
  refine edge_uniform_tuned_retained_of_short_path_mass (span := n) vertices (by omega)
    positive G w ?_ budget
  dsimp only
  rintro ⟨s,t,demand,⟨p⟩⟩
  exact ⟨s,t,demand,p,Nat.le_of_lt (by simpa using p.edgeLength_lt_card)⟩

end DirectedFlowCutGap.ExactFlowCutGap
