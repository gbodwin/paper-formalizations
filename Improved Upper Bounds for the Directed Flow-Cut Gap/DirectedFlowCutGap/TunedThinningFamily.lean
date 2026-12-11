import DirectedFlowCutGap.ExactEdgeFactorThinning
import DirectedFlowCutGap.WeakDecompositionCriticalBudgets
import DirectedFlowCutGap.WeakDecompositionPositiveArcCount

/-! The tuned reweighting can spend a quantitative increase in budget
without invoking an oracle at the enlarged factor. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal
open WeakDecomposition (positiveArcs)

private theorem tuned_quota {factor W U multiplier cardCap : ℝ} (factorOne : 1 ≤ factor)
    (mOne : 1 ≤ multiplier) (wNonneg : 0 ≤ W) (cardNonneg : 0 ≤ cardCap) (original : W ≤ U)
    (reweighted : U ≤ (1+(factor*multiplier)⁻¹)*W)
    (density : 2*cardCap+factor*W ≤ factor^2*multiplier*W) :
    (U-W)*(4*cardCap+2*(2*factor)*U) ≤ (2*factor)*U^2 := by
  have factorPos : 0 < factor := by linarith
  have multiplierPos : 0 < multiplier := by linarith
  have uNonneg : 0 ≤ U := wNonneg.trans original
  have productPos : 0 < factor*multiplier := mul_pos factorPos multiplierPos
  have plusPos : 0 < factor*multiplier+1 := by linarith
  have ratio : (1+(factor*multiplier)⁻¹)*W = (W*(factor*multiplier+1))/(factor*multiplier) := by
    field_simp
  have ratioBound : U*(factor*multiplier) ≤ W*(factor*multiplier+1) :=
    (le_div_iff₀ productPos).mp (ratio ▸ reweighted)
  have relative : U-W ≤ U/(factor*multiplier+1) := by
    apply (le_div_iff₀ plusPos).mpr
    nlinarith only [ratioBound]
  have mulOne : 1 ≤ factor*multiplier := one_le_mul_of_one_le_of_one_le factorOne mOne
  have gain : 0 ≤ factor^2*multiplier-factor := by
    have := mul_nonneg factorPos.le (sub_nonneg.mpr mulOne)
    nlinarith only [this]
  have shifted := mul_nonneg gain (sub_nonneg.mpr original)
  have sumBound : 4*cardCap+2*(2*factor)*U ≤ 2*factor*U*(factor*multiplier+1) := by
    nlinarith only [density,shifted]
  calc
    _ ≤ (U/(factor*multiplier+1))*(4*cardCap+2*(2*factor)*U) :=
      mul_le_mul_of_nonneg_right relative (by positivity)
    _ ≤ (U/(factor*multiplier+1))*(2*factor*U*(factor*multiplier+1)) :=
      mul_le_mul_of_nonneg_left sumBound (div_nonneg uNonneg plusPos.le)
    _ = _ := by field_simp

private theorem edge_uniform_of_thinning_support_atMost {n multiplier : ℕ} {arcCap : ℝ} {W : ℝ≥0}
    (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (totalOne : 1 ≤ W)
    (weightBound : totalEdgeWeight G w ≤ W)
    (supportBound : ((positiveArcs G (budgetReweight (efg n W*multiplier) w)).card : ℝ) ≤ arcCap)
    (condition : let a : ℝ := efg n W
      2*arcCap+a*(W : ℝ) ≤ a^2*(multiplier : ℝ)*(W : ℝ)) :
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40 * (efg n W : ℝ) * (w e : ℝ) := by
  classical
  let a := efg n W
  let k := a*multiplier
  let q := budgetReweight k w
  let U := totalEdgeWeight G q
  have nPos : 0 < n := by omega
  have active : 0 < a := efg_pos_of_big_budget vertices totalOne
  have aOne : (1 : ℝ) ≤ a := by exact_mod_cast active
  have mOne : (1 : ℝ) ≤ multiplier := by exact_mod_cast positive
  have aLe : a ≤ n := (efg_le_path_length n W).trans (Nat.sub_le ..)
  have oracle : HasEdgeRoundingFactor G q ((5*a : ℕ) : ℝ) := by
    by_cases small : U ≤ W
    · apply WeakDecomposition.edge_factor_mono (efg_round_atMost nPos G q small)
      exact_mod_cast (show a ≤ 5*a by omega)
    · have Wle : (W : ℝ) ≤ (U : ℝ) := NNReal.coe_le_coe.mpr (le_of_not_ge small)
      have wt : U ≤ budgetScale k * W :=
        (budgetReweight_total k G w).trans (mul_le_mul_of_nonneg_left weightBound bot_le)
      have wtReal := NNReal.coe_le_coe.mpr wt
      have reweighted : (U : ℝ) ≤ (1+((a : ℝ)*(multiplier : ℝ))⁻¹)*(W : ℝ) := by
        have kn : (a : ℝ)*(multiplier : ℝ) ≠ 0 := by positivity
        have scale : (budgetScale k : ℝ) = 1+((a : ℝ)*(multiplier : ℝ))⁻¹ := by
          have castK : ((k : ℝ≥0) : ℝ) = (a : ℝ)*(multiplier : ℝ) := by
            simp [k]
          simp only [budgetScale,NNReal.coe_div,NNReal.coe_add,NNReal.coe_one,castK]
          field_simp
        rw [NNReal.coe_mul,scale] at wtReal
        exact wtReal
      have wOne : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast totalOne
      have Uone : (1 : ℝ) ≤ (U : ℝ) := wOne.trans Wle
      have size : 2 ≤ (2*(a : ℝ))*(U : ℝ) := by nlinarith only [aOne,Uone,mul_nonneg (sub_nonneg.mpr aOne) (sub_nonneg.mpr Uone)]
      let active := positiveArcs G q
      have count : (active.card : ℝ) ≤ arcCap := supportBound
      have activeSubset : active ⊆ graphEdges G := Finset.filter_subset _ _
      have zeroOutside (e : Fin n × Fin n) (actual : e ∈ graphEdges G) (outside : e ∉ active) : q e = 0 := by
        by_contra! nonzero
        exact outside (Finset.mem_filter.mpr ⟨actual,lt_of_le_of_ne bot_le (Ne.symm nonzero)⟩)
      have quota := tuned_quota aOne mOne W.coe_nonneg ((Nat.cast_nonneg active.card).trans count) Wle reweighted condition
      have thinned := graph_rounding_of_thinning_on nPos G q W (rate := 2*(a : ℝ))
        (by positivity) active activeSubset zeroOutside count size quota
      convert thinned using 1
      push_cast
      ring
  obtain ⟨X,valid,marginal⟩ := edge_uniform_of_certified_factor_scale_atMost nPos positive active aLe
    (by omega : a ≤ 5*a) G w weightBound oracle
  refine ⟨X,valid,fun e => (marginal e).trans ?_⟩
  push_cast
  change 8*(5*(a : ℝ))*(w e : ℝ) ≤ 40*(a : ℝ)*(w e : ℝ)
  nlinarith

private theorem edge_uniform_of_thinning_support {n multiplier : ℕ} {arcCap : ℝ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (totalOne : 1 ≤ totalEdgeWeight G w)
    (supportBound : let W := totalEdgeWeight G w
      ((positiveArcs G (budgetReweight (efg n W*multiplier) w)).card : ℝ) ≤ arcCap)
    (condition : let W := totalEdgeWeight G w
      let a : ℝ := efg n W
      2*arcCap+a*(W : ℝ) ≤ a^2*(multiplier : ℝ)*(W : ℝ)) :
    let W := totalEdgeWeight G w
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40 * (efg n W : ℝ) * (w e : ℝ) :=
  edge_uniform_of_thinning_support_atMost vertices positive G w totalOne le_rfl supportBound condition

theorem edge_uniform_of_thinning_budget {n multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (totalOne : 1 ≤ totalEdgeWeight G w)
    (condition : let W := totalEdgeWeight G w
      let a : ℝ := efg n W
      2*((graphEdges G).card : ℝ)+a*(W : ℝ) ≤ a^2*(multiplier : ℝ)*(W : ℝ)) :
    let W := totalEdgeWeight G w
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40 * (efg n W : ℝ) * (w e : ℝ) :=
  edge_uniform_of_thinning_support vertices positive G w totalOne
    (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) condition

private theorem reweighted_support_subset {n k : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    positiveArcs G (budgetReweight k w) ⊆ positiveArcs G w := by
  intro e support
  obtain ⟨actual,weighted⟩ := Finset.mem_filter.mp support
  apply Finset.mem_filter.mpr
  refine ⟨actual,?_⟩
  by_contra! invalid
  have zero : w e = 0 := le_antisymm invalid bot_le
  simp [budgetReweight,zero] at weighted

/-- A fixed cap controls both the precision and the original marginal factor. -/
theorem edge_uniform_of_positive_thinning_budget_atMost {n multiplier : ℕ} {W : ℝ≥0} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (totalOne : 1 ≤ W)
    (weightBound : totalEdgeWeight G w ≤ W)
    (condition : let a : ℝ := efg n W
      2*((positiveArcs G w).card : ℝ)+a*(W : ℝ) ≤ a^2*(multiplier : ℝ)*(W : ℝ)) :
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40 * (efg n W : ℝ) * (w e : ℝ) :=
  edge_uniform_of_thinning_support_atMost vertices positive G w totalOne weightBound
    (by exact_mod_cast Finset.card_le_card (reweighted_support_subset G w)) condition

theorem edge_uniform_of_positive_thinning_budget {n multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (totalOne : 1 ≤ totalEdgeWeight G w)
    (condition : let W := totalEdgeWeight G w
      let a : ℝ := efg n W
      2*((positiveArcs G w).card : ℝ)+a*(W : ℝ) ≤ a^2*(multiplier : ℝ)*(W : ℝ)) :
    let W := totalEdgeWeight G w
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40 * (efg n W : ℝ) * (w e : ℝ) :=
  edge_uniform_of_positive_thinning_budget_atMost vertices positive G w totalOne le_rfl condition

/-- This sharper condition counts only arcs that survive the tuned reweighting. -/
theorem edge_uniform_of_retained_thinning_budget {n multiplier : ℕ} (vertices : 2 ≤ n)
    (positive : 0 < multiplier) (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (totalOne : 1 ≤ totalEdgeWeight G w)
    (condition : let W := totalEdgeWeight G w
      let a := efg n W
      let count := (positiveArcs G (budgetReweight (a*multiplier) w)).card
      2*(count : ℝ)+(a : ℝ)*(W : ℝ) ≤ (a : ℝ)^2*(multiplier : ℝ)*(W : ℝ)) :
    let W := totalEdgeWeight G w
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40 * (efg n W : ℝ) * (w e : ℝ) :=
  edge_uniform_of_thinning_support vertices positive G w totalOne le_rfl condition

/-- The multiplier for an arc count at a fixed weight cap. -/
noncomputable def thinningCountMultiplier (n : ℕ) (W : ℝ≥0) (arcCount : ℕ) : ℕ :=
  let a : ℝ := efg n W
  1+⌈(2*(arcCount : ℝ))/(a^2*(W : ℝ))⌉₊

theorem thinningCountMultiplier_pos (n : ℕ) (W : ℝ≥0) (arcCount : ℕ) :
    0 < thinningCountMultiplier n W arcCount := by simp [thinningCountMultiplier,Nat.one_add]

theorem thinningCountMultiplier_le (n : ℕ) (W : ℝ≥0) (arcCount : ℕ) :
    let a : ℝ := efg n W
    (thinningCountMultiplier n W arcCount : ℝ) ≤ 2+(2*(arcCount : ℝ))/(a^2*(W : ℝ)) := by
  dsimp only
  unfold thinningCountMultiplier
  push_cast
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (2*(arcCount : ℝ))/((efg n W : ℝ)^2*(W : ℝ)) by positivity)
  linarith

theorem thinningCountMultiplier_mono (n : ℕ) (W : ℝ≥0) {lower upper : ℕ} (ordered : lower ≤ upper) :
    thinningCountMultiplier n W lower ≤ thinningCountMultiplier n W upper := by
  unfold thinningCountMultiplier
  apply Nat.add_le_add_left
  apply Nat.ceil_mono
  have counts : (lower : ℝ) ≤ upper := by exact_mod_cast ordered
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left counts (by norm_num)) (by positivity)

noncomputable def thinningMultiplier {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) : ℕ :=
  thinningCountMultiplier n (totalEdgeWeight G w) (graphEdges G).card

theorem thinningMultiplier_pos {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    0 < thinningMultiplier G w :=
  thinningCountMultiplier_pos n (totalEdgeWeight G w) (graphEdges G).card

theorem thinningMultiplier_le {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let W := totalEdgeWeight G w
    let a : ℝ := efg n W
    (thinningMultiplier G w : ℝ) ≤ 2+(2*((graphEdges G).card : ℝ))/(a^2*(W : ℝ)) :=
  thinningCountMultiplier_le n (totalEdgeWeight G w) (graphEdges G).card

theorem thinningCountMultiplier_covers {n : ℕ} (vertices : 2 ≤ n) (W : ℝ≥0)
    (totalOne : 1 ≤ W) (arcCount : ℕ) :
    let a : ℝ := efg n W
    2*(arcCount : ℝ)+a*(W : ℝ) ≤ a^2*(thinningCountMultiplier n W arcCount : ℝ)*(W : ℝ) := by
  unfold thinningCountMultiplier
  let a : ℝ := efg n W
  have aOne : 1 ≤ a := by
    have positive : 1 ≤ efg n W := efg_pos_of_big_budget vertices totalOne
    change (1 : ℝ) ≤ (efg n W : ℝ)
    exact_mod_cast positive
  have wPos : 0 < (W : ℝ) := by exact_mod_cast (show 0 < W from zero_lt_one.trans_le totalOne)
  have massPos : 0 < a^2*(W : ℝ) := by positivity
  have covers := (div_le_iff₀ massPos).mp (Nat.le_ceil ((2*(arcCount : ℝ))/(a^2*(W : ℝ))))
  have base : a*(W : ℝ) ≤ a^2*(W : ℝ) := by
    have aNonneg : 0 ≤ a := by linarith
    have baseFactor : a ≤ a^2 := by nlinarith only [mul_nonneg aNonneg (sub_nonneg.mpr aOne)]
    exact mul_le_mul_of_nonneg_right baseFactor wPos.le
  push_cast
  nlinarith only [covers,base]

theorem thinningMultiplier_covers {n : ℕ} (vertices : 2 ≤ n) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (totalOne : 1 ≤ totalEdgeWeight G w) :
    let W := totalEdgeWeight G w
    let a : ℝ := efg n W
    2*((graphEdges G).card : ℝ)+a*(W : ℝ) ≤ a^2*(thinningMultiplier G w : ℝ)*(W : ℝ) :=
  thinningCountMultiplier_covers vertices (totalEdgeWeight G w) totalOne (graphEdges G).card

theorem edge_uniform_thinning_adaptive {n : ℕ} (vertices : 2 ≤ n) (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let W := totalEdgeWeight G w
    let T := factorScaledEdgeHorizon n (thinningMultiplier G w) W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40*(efg n W : ℝ)*(w e : ℝ) := by
  by_cases small : totalEdgeWeight G w < 1
  · refine ⟨fun _ => ∅,fun _ => ⟨Finset.empty_subset _,TinyEdgePreprocessing.empty_cut_of_total_lt_one G w small⟩,?_⟩
    intro e
    simp
    positivity
  · exact edge_uniform_of_thinning_budget vertices (thinningMultiplier_pos G w) G w (le_of_not_gt small)
      (thinningMultiplier_covers vertices G w (le_of_not_gt small))


/-- The tuned horizon can use the number of positively weighted actual arcs. -/
noncomputable def positiveThinningMultiplier {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) : ℕ :=
  thinningCountMultiplier n (totalEdgeWeight G w) (positiveArcs G w).card

theorem positiveThinningMultiplier_pos {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    0 < positiveThinningMultiplier G w :=
  thinningCountMultiplier_pos n (totalEdgeWeight G w) (positiveArcs G w).card

theorem positiveThinningMultiplier_le {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let W := totalEdgeWeight G w
    let a : ℝ := efg n W
    (positiveThinningMultiplier G w : ℝ) ≤ 2+(2*((positiveArcs G w).card : ℝ))/(a^2*(W : ℝ)) :=
  thinningCountMultiplier_le n (totalEdgeWeight G w) (positiveArcs G w).card

theorem edge_uniform_positive_thinning_adaptive {n : ℕ} (vertices : 2 ≤ n)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let W := totalEdgeWeight G w
    let T := factorScaledEdgeHorizon n (positiveThinningMultiplier G w) W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40*(efg n W : ℝ)*(w e : ℝ) := by
  by_cases small : totalEdgeWeight G w < 1
  · refine ⟨fun _ => ∅,fun _ => ⟨Finset.empty_subset _,TinyEdgePreprocessing.empty_cut_of_total_lt_one G w small⟩,?_⟩
    intro e
    simp
    positivity
  · exact edge_uniform_of_positive_thinning_budget vertices (positiveThinningMultiplier_pos G w) G w
      (le_of_not_gt small) (thinningCountMultiplier_covers vertices (totalEdgeWeight G w) (le_of_not_gt small) (positiveArcs G w).card)

end DirectedFlowCutGap.ExactFlowCutGap
