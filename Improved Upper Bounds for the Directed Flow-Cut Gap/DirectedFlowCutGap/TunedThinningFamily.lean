import DirectedFlowCutGap.ExactEdgeFactorThinning
import DirectedFlowCutGap.WeakDecompositionCriticalBudgets

/-! The tuned reweighting can spend a quantitative increase in budget
without invoking an oracle at the enlarged factor. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal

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
        40 * (efg n W : ℝ) * (w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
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
      have wt : U ≤ budgetScale k * W := budgetReweight_total k G w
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
      have quota := tuned_quota aOne mOne W.coe_nonneg (Nat.cast_nonneg (graphEdges G).card) Wle reweighted condition
      have thinned := graph_rounding_of_thinning nPos G q W (rate := 2*(a : ℝ)) (cardCap := (graphEdges G).card)
        (by positivity) le_rfl size quota
      convert thinned using 1
      push_cast
      ring
  obtain ⟨X,valid,marginal⟩ := edge_uniform_of_certified_factor_scale nPos positive active aLe
    (by omega : a ≤ 5*a) G w oracle
  refine ⟨X,valid,fun e => (marginal e).trans ?_⟩
  push_cast
  change 8*(5*(a : ℝ))*(w e : ℝ) ≤ 40*(a : ℝ)*(w e : ℝ)
  nlinarith

noncomputable def thinningMultiplier {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) : ℕ :=
  let W := totalEdgeWeight G w
  let a : ℝ := efg n W
  1+⌈(2*((graphEdges G).card : ℝ))/(a^2*(W : ℝ))⌉₊

theorem thinningMultiplier_pos {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    0 < thinningMultiplier G w := by simp [thinningMultiplier,Nat.one_add]

theorem thinningMultiplier_le {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let W := totalEdgeWeight G w
    let a : ℝ := efg n W
    (thinningMultiplier G w : ℝ) ≤ 2+(2*((graphEdges G).card : ℝ))/(a^2*(W : ℝ)) := by
  dsimp only
  unfold thinningMultiplier
  push_cast
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (2*((graphEdges G).card : ℝ))/
      ((efg n (totalEdgeWeight G w) : ℝ)^2*(totalEdgeWeight G w : ℝ)) by positivity)
  linarith

theorem thinningMultiplier_covers {n : ℕ} (vertices : 2 ≤ n) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (totalOne : 1 ≤ totalEdgeWeight G w) :
    let W := totalEdgeWeight G w
    let a : ℝ := efg n W
    2*((graphEdges G).card : ℝ)+a*(W : ℝ) ≤ a^2*(thinningMultiplier G w : ℝ)*(W : ℝ) := by
  let W := totalEdgeWeight G w
  let a : ℝ := efg n W
  have aOne : 1 ≤ a := by
    have positive : 1 ≤ efg n W := efg_pos_of_big_budget vertices totalOne
    change (1 : ℝ) ≤ (efg n W : ℝ)
    exact_mod_cast positive
  have wPos : 0 < (W : ℝ) := by exact_mod_cast (show 0 < W from zero_lt_one.trans_le totalOne)
  have massPos : 0 < a^2*(W : ℝ) := by positivity
  have covers := (div_le_iff₀ massPos).mp (Nat.le_ceil ((2*((graphEdges G).card : ℝ))/(a^2*(W : ℝ))))
  have base : a*(W : ℝ) ≤ a^2*(W : ℝ) := by
    have aNonneg : 0 ≤ a := by linarith
    have baseFactor : a ≤ a^2 := by nlinarith only [mul_nonneg aNonneg (sub_nonneg.mpr aOne)]
    exact mul_le_mul_of_nonneg_right baseFactor wPos.le
  change 2*((graphEdges G).card : ℝ)+a*(W : ℝ) ≤ a^2*(thinningMultiplier G w : ℝ)*(W : ℝ)
  unfold thinningMultiplier
  change 2*((graphEdges G).card : ℝ)+a*(W : ℝ) ≤
    a^2*((1+⌈(2*((graphEdges G).card : ℝ))/(a^2*(W : ℝ))⌉₊ : ℕ) : ℝ)*(W : ℝ)
  push_cast
  nlinarith only [covers,base]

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

end DirectedFlowCutGap.ExactFlowCutGap
