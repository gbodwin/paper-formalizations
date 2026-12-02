import DirectedFlowCutGap.WeakDecompositionDyadicBudgets

/-! Scale by `1 + 1/k` after dropping weights at most `1/(n(k+1))`.
The floor gives a family at the horizon for `nk`, and the factor can be
queried at the correspondingly smaller budget. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal ENNReal BigOperators
open WeakDecomposition

noncomputable section

def budgetScale (k : Nat) : ℝ≥0 := ((k : ℝ≥0) + 1) / (k : ℝ≥0)

def budgetReweight {n : Nat} (k : Nat) (w : Fin n × Fin n → ℝ≥0) (e : Fin n × Fin n) : ℝ≥0 :=
  if w e ≤ ((n : ℝ≥0) * ((k : ℝ≥0) + 1))⁻¹ then 0 else budgetScale k * w e

private theorem scale_value {k : Nat} (positive : 0 < k) :
    budgetScale k = 1 + (k : ℝ≥0)⁻¹ := by
  have nz : (k : ℝ≥0) ≠ 0 := by exact_mod_cast positive.ne'
  unfold budgetScale
  field_simp

private theorem scale_upper {k : Nat} (positive : 0 < k) : budgetScale k ≤ 2 := by
  have enough : (1 : ℝ≥0) ≤ (k : ℝ≥0) := by exact_mod_cast positive
  have inverse : (k : ℝ≥0)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr enough
  calc
    budgetScale k = 1 + (k : ℝ≥0)⁻¹ := scale_value positive
    _ ≤ 1 + 1 := add_le_add le_rfl inverse
    _ = 2 := by norm_num

private theorem scale_cutoff {n k : Nat} (vertices : 0 < n) (precision : 0 < k) :
    budgetScale k * ((n : ℝ≥0) * ((k : ℝ≥0) + 1))⁻¹ = ((n : ℝ≥0) * (k : ℝ≥0))⁻¹ := by
  have n₀ : (n : ℝ≥0) ≠ 0 := by exact_mod_cast vertices.ne'
  have k₀ : (k : ℝ≥0) ≠ 0 := by exact_mod_cast precision.ne'
  unfold budgetScale
  field_simp

private theorem reweight_upper {n : Nat} (k : Nat) (w : Fin n × Fin n → ℝ≥0) (e : Fin n × Fin n) :
    budgetReweight k w e ≤ budgetScale k * w e := by
  unfold budgetReweight
  split
  · exact zero_le
  · exact le_rfl

private theorem reweight_floor {n k : Nat} (vertices : 0 < n) (precision : 0 < k)
    (w : Fin n × Fin n → ℝ≥0) (e : Fin n × Fin n) (positive : 0 < budgetReweight k w e) :
    ((n : ℝ≥0) * (k : ℝ≥0))⁻¹ ≤ budgetReweight k w e := by
  by_cases tiny : w e ≤ ((n : ℝ≥0) * ((k : ℝ≥0) + 1))⁻¹
  · rw [budgetReweight, ite_eq_left tiny] at positive
    exact (lt_irrefl _ positive).elim
  · rw [budgetReweight, ite_eq_right tiny, ← scale_cutoff vertices precision]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge tiny) bot_le

private theorem reweight_path {n k : Nat} (vertices : 0 < n) (precision : 0 < k)
    {G : Digraph (Fin n)} {s t : Fin n} (p : SimplePath G s t) (w : Fin n × Fin n → ℝ≥0)
    (large : 1 ≤ p.edgeWeight w) : 1 ≤ p.edgeWeight (budgetReweight k w) := by
  have perEdge (e : Fin n × Fin n) : budgetScale k * w e ≤
      budgetReweight k w e + ((n : ℝ≥0) * (k : ℝ≥0))⁻¹ := by
    unfold budgetReweight
    split
    · rename_i small
      rw [zero_add, ← scale_cutoff vertices precision]
      exact mul_le_mul_of_nonneg_left small bot_le
    · exact le_add_of_nonneg_right bot_le
  have summed : budgetScale k * p.edgeWeight w ≤ p.edgeWeight (budgetReweight k w) +
      (p.edgeLength : ℝ≥0) * ((n : ℝ≥0) * (k : ℝ≥0))⁻¹ := by
    simpa [SimplePath.edgeWeight, Finset.mul_sum, Finset.sum_add_distrib] using
      (Finset.sum_le_sum fun e (_ : e ∈ p.edges) => perEdge e)
  have count : (p.edgeLength : ℝ≥0) ≤ (n : ℝ≥0) := by
    exact_mod_cast (show p.edgeLength ≤ n from by simpa using p.edgeLength_lt_card.le)
  have charge : (p.edgeLength : ℝ≥0) * ((n : ℝ≥0) * (k : ℝ≥0))⁻¹ ≤ (k : ℝ≥0)⁻¹ := by
    refine (mul_le_mul_of_nonneg_right count bot_le).trans_eq ?_
    have n₀ : (n : ℝ≥0) ≠ 0 := by exact_mod_cast vertices.ne'
    have k₀ : (k : ℝ≥0) ≠ 0 := by exact_mod_cast precision.ne'
    field_simp
  have starts : budgetScale k ≤ budgetScale k * p.edgeWeight w := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left large (show 0 ≤ budgetScale k from bot_le)
  have preserved := starts.trans (summed.trans (add_le_add le_rfl charge))
  rw [scale_value precision] at preserved
  exact le_of_add_le_add_right preserved

theorem budgetReweight_demands {n k : Nat} (vertices : 0 < n) (precision : 0 < k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    edgeThresholdDemands G w ⊆ edgeThresholdDemands G (budgetReweight k w) := by
  rintro ⟨s, t⟩ demand
  apply (coe_le_edgeDistance_iff G (budgetReweight k w) s t 1).mpr
  intro p
  exact reweight_path vertices precision p w ((coe_le_edgeDistance_iff G w s t 1).mp demand p)

theorem budgetReweight_total {n : Nat} (k : Nat) (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    totalEdgeWeight G (budgetReweight k w) ≤ budgetScale k * totalEdgeWeight G w := by
  unfold totalEdgeWeight
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => reweight_upper k w e

private theorem family_of_tunable_floor {n k : Nat} (vertices : 0 < n) (precision : 0 < k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (α : ℝ) (factor : 1 ≤ α)
    (rounds : HasEdgeRoundingFactor G (budgetReweight k w) α) :
    let T := edgeHorizon (n * k) (totalEdgeWeight G w)
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤ 8 * α * (w e : ℝ) := by
  classical
  let q := budgetReweight k w
  let a (e : Fin n × Fin n) : ℝ := actualEdgeWeight G q e
  let m : ℝ := ↑(n * k : Nat)
  let δ : ℝ := m⁻¹
  let W : ℝ := totalEdgeWeight G w
  let T := edgeHorizon (n * k) (totalEdgeWeight G w)
  have mpos : 0 < m := by
    change 0 < ((n * k : Nat) : ℝ)
    exact_mod_cast Nat.mul_pos vertices precision
  have δpos : 0 < δ := inv_pos.mpr mpos
  have nonnegative (e : Fin n × Fin n) : 0 ≤ a e := (actualEdgeWeight G q e).coe_nonneg
  have positiveFloor (e : Fin n × Fin n) (positive : 0 < a e) : δ ≤ a e := by
    by_cases adjacent : G.Adj e.1 e.2
    · have present : 0 < q e := by simpa [a, actualEdgeWeight, adjacent] using positive
      have atLeast := reweight_floor vertices precision w e present
      simpa [δ, m, a, actualEdgeWeight, adjacent] using NNReal.coe_le_coe.mpr atLeast
    · simp [a, actualEdgeWeight, adjacent] at positive
  have pointwise (e : Fin n × Fin n) : a e ≤ 2 * (w e : ℝ) := by
    have paid : q e ≤ 2 * w e := (reweight_upper k w e).trans
      (mul_le_mul_of_nonneg_right (scale_upper precision) bot_le)
    by_cases adjacent : G.Adj e.1 e.2
    · simpa [a, actualEdgeWeight, adjacent] using NNReal.coe_le_coe.mpr paid
    · simp [a, actualEdgeWeight, adjacent]
  have sumW : (∑ e, a e) ≤ 2 * W := by
    rw [show (∑ e, a e) = (totalEdgeWeight G q : ℝ) from sum_actualEdgeWeight G q]
    have cap := (budgetReweight_total k G w).trans
      (mul_le_mul_of_nonneg_right (scale_upper precision) (show 0 ≤ totalEdgeWeight G w from bot_le))
    exact_mod_cast cap
  have n_le_m : (n : ℝ) ≤ m := by
    change (n : ℝ) ≤ ((n * k : Nat) : ℝ)
    exact_mod_cast Nat.le_mul_of_pos_right n precision
  have floorSum : (∑ _ : Fin n × Fin n, δ) ≤ m := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have bound : (n : ℝ) * (n : ℝ) ≤ m * m := by gcongr
    refine (mul_le_mul_of_nonneg_right bound δpos.le).trans_eq ?_
    unfold δ
    field_simp
  have sumCap : (∑ e, max δ (a e)) ≤ 2 * W + m := by
    calc
      _ ≤ ∑ e, (a e + δ) := Finset.sum_le_sum fun e _ =>
        max_le (by linarith [nonnegative e]) (by linarith [δpos])
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add sumW floorSum
  have sumPos : 0 < ∑ e, max δ (a e) := by
    let v : Fin n := ⟨0, vertices⟩
    exact δpos.trans_le ((le_max_left _ _).trans
      (Finset.single_le_sum (fun e _ => δpos.le.trans (le_max_left _ _)) (Finset.mem_univ (v, v))))
  have ratio : (∑ e, max δ (a e)) / δ ≤ m * (2 * W + m) := by
    simpa [δ, div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right sumCap mpos.le
  have ceil : 2 * m * Real.log (m * (2 * W + m)) ≤ (T : ℝ) := by
    let x := 2 * m * Real.log (m * (2 * W + m))
    have rounded : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have successor : (⌈x⌉₊ : ℝ) ≤ (T : ℝ) := by
      change (⌈x⌉₊ : ℝ) ≤ ((⌈x⌉₊ + 1 : Nat) : ℝ)
      exact_mod_cast Nat.le_succ ⌈x⌉₊
    exact rounded.trans successor
  have horizon : Real.log ((∑ e, max δ (a e)) / δ) ≤ ((2 * m)⁻¹ : ℝ) * (T : ℝ) := by
    have logged := Real.log_le_log (div_pos sumPos δpos) ratio
    have enough : Real.log (m * (2 * W + m)) ≤ (T : ℝ) / (2 * m) :=
      (le_div_iff₀ (by positivity : 0 < 2 * m)).mpr (by nlinarith [ceil])
    simpa [div_eq_mul_inv, mul_comm] using logged.trans enough
  have scale : ((2 * m)⁻¹ : ℝ) ≤ δ * α := by
    have invBound : ((2 * m)⁻¹ : ℝ) ≤ δ := inv_anti₀ mpos (by linarith)
    exact invBound.trans (le_mul_of_one_le_right δpos.le factor)
  obtain ⟨X, valid, _, marginal⟩ := family_of_positive_floor a α δ ((2 * m)⁻¹)
    (fun X => X ⊆ graphEdges G ∧ IsIntegralEdgeCut G X (edgeThresholdDemands G q))
    nonnegative (by linarith) δpos (by positivity) positiveFloor scale rounds.real_cost_round
    T (edgeHorizon_pos _ _) horizon
  refine ⟨X, fun i => ⟨(valid i).1, fun s t demand => ?_⟩, fun e => ?_⟩
  · exact (valid i).2 s t (budgetReweight_demands vertices precision G w demand)
  · calc
      _ ≤ 4 * α * a e := marginal e
      _ ≤ 4 * α * (2 * (w e : ℝ)) := mul_le_mul_of_nonneg_left (pointwise e) (by positivity)
      _ = _ := by ring

theorem edge_uniform_with_budget_slack {n k : Nat} (vertices : 0 < n) (precision : 0 < k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (loss : ℝ)
    (compare : (efg n (budgetScale k * totalEdgeWeight G w) : ℝ) ≤
      loss * (efg n (totalEdgeWeight G w) : ℝ)) :
    ∃ T ≤ edgeHorizon (n * k) (totalEdgeWeight G w), 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
          8 * loss * (efg n (totalEdgeWeight G w) : ℝ) * (w e : ℝ) := by
  classical
  let q := budgetReweight k w
  let α := efg n (budgetScale k * totalEdgeWeight G w)
  have oracle : HasEdgeRoundingFactor G q (α : ℝ) :=
    efg_round_atMost vertices G q (budgetReweight_total k G w)
  by_cases zero : α = 0
  · obtain ⟨Y, valid, price⟩ := oracle.real_cost_round (fun _ => 1) (fun _ => zero_le_one)
    have card : (Y.card : ℝ) ≤ 0 := by simpa [zero] using price
    have noEdges : Y = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (by exact_mod_cast card))
    subst Y
    refine ⟨1, edgeHorizon_pos .., Nat.one_pos, fun _ => ∅, fun _ => ⟨valid.1, ?_⟩, fun e => ?_⟩
    · exact fun s t demand => valid.2 s t (budgetReweight_demands vertices precision G w demand)
    · have paid : (0 : ℝ) ≤ loss * (efg n (totalEdgeWeight G w) : ℝ) := by
        simpa only [← show α = efg n (budgetScale k * totalEdgeWeight G w) from rfl, zero, Nat.cast_zero] using compare
      simpa [mul_assoc] using mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) paid) (w e).coe_nonneg
  have one : (1 : ℝ) ≤ α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
  obtain ⟨X, valid, marginal⟩ := family_of_tunable_floor vertices precision G w (α : ℝ) one oracle
  refine ⟨_, le_rfl, edgeHorizon_pos .., X, valid, fun e => (marginal e).trans ?_⟩
  have multiplied := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left compare (by norm_num : (0 : ℝ) ≤ 8)) (w e).coe_nonneg
  simpa only [mul_assoc] using multiplied

/-- The first budget, in the sense of an infimum, where the exact factor
reaches the given power of two. The bound need not be attained there. -/
def criticalFactorBudget (n level : Nat) : ℝ≥0 := sInf {U : ℝ≥0 | 2^level ≤ efg n U}

def criticalFactorWindow (n k level : Nat) : Set ℝ≥0 :=
  Set.Icc (criticalFactorBudget n level / budgetScale k) (criticalFactorBudget n level)

theorem exceptional_budget_in_critical_window {n k : Nat} (vertices : 2 ≤ n) (precision : 0 < k)
    {W : ℝ≥0} (unit : 1 ≤ W) (exceptional : 2 * efg n W < efg n (budgetScale k * W)) :
    ∃ level : Nat, 1 ≤ level ∧ level ≤ (n - 1).log2 ∧ W ∈ criticalFactorWindow n k level := by
  let f := efg n W
  let level := f.log2 + 1
  have npos : 0 < n := by omega
  have fpos : 0 < f := efg_pos_of_big_budget vertices unit
  obtain ⟨left, right⟩ := (Nat.log2_eq_iff fpos.ne').mp (show f.log2 = f.log2 from rfl)
  have low : f < 2^level := right
  have high : 2^level ≤ efg n (budgetScale k * W) := by
    change 2^(f.log2 + 1) ≤ _
    rw [pow_succ]
    exact (Nat.mul_le_mul_right 2 left).trans (by simpa only [mul_comm] using exceptional.le)
  have index : level ≤ (n - 1).log2 :=
    (Nat.le_log2 (by omega : n - 1 ≠ 0)).mpr (high.trans (efg_le_path_length n _))
  let S := {U : ℝ≥0 | 2^level ≤ efg n U}
  have present : budgetScale k * W ∈ S := high
  have below : W ≤ criticalFactorBudget n level := by
    apply le_csInf (Set.nonempty_of_mem present)
    intro U belongs
    by_contra! smaller
    exact (not_le_of_gt low) ((show 2^level ≤ efg n U from belongs).trans (efg_mono_weight npos smaller.le))
  have above : criticalFactorBudget n level ≤ budgetScale k * W :=
    csInf_le (show BddBelow S from ⟨0, fun _ _ => bot_le⟩) present
  have scalePos : 0 < budgetScale k := by rw [scale_value precision]; positivity
  refine ⟨level, Nat.succ_pos _, index, ?_⟩
  exact ⟨(div_le_iff₀ scalePos).mpr (by rwa [mul_comm]), below⟩

/-- With `k` units of extra horizon, all possible exceptions lie in at
most `log₂(n−1)` windows with endpoint ratio `1 + 1/k`. -/
theorem edge_uniform_or_critical_window {n k : Nat} (vertices : 2 ≤ n) (precision : 0 < k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let W := totalEdgeWeight G w
    (∃ level : Nat, 1 ≤ level ∧ level ≤ (n - 1).log2 ∧ W ∈ criticalFactorWindow n k level) ∨
    ∃ T ≤ edgeHorizon (n * k) W, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
          16 * (efg n W : ℝ) * (w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  dsimp only
  by_cases small : W < 1
  · right
    refine ⟨1, edgeHorizon_pos .., Nat.one_pos, fun _ => ∅,
      fun _ => ⟨Finset.empty_subset _, TinyEdgePreprocessing.empty_cut_of_total_lt_one G w small⟩, ?_⟩
    intro e
    simp
    positivity
  · by_cases grows : 2 * efg n W < efg n (budgetScale k * W)
    · exact Or.inl (exceptional_budget_in_critical_window vertices precision (le_of_not_gt small) grows)
    · have npos : 0 < n := by omega
      have comparison : (efg n (budgetScale k * W) : ℝ) ≤ 2 * (efg n W : ℝ) := by
        exact_mod_cast le_of_not_gt grows
      exact Or.inr (by simpa only [show (8 : ℝ) * 2 = 16 by norm_num] using
        edge_uniform_with_budget_slack npos precision G w 2 comparison)

end
end DirectedFlowCutGap.ExactFlowCutGap
