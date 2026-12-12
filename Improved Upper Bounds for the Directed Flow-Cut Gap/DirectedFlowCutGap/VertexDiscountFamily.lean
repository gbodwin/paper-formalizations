import DirectedFlowCutGap.VertexDiscountPaths

/-! A vertex-near-linear uniform edge family at the original gap
factor when the discounted mass fits the original weight budget. -/
namespace DirectedFlowCutGap.VertexDiscountFamily

noncomputable section
open scoped NNReal BigOperators
open VertexDiscountPaths (discount floorAt adjusted residual bounds preserve)
open ExactFlowCutGap (efg edge_uniform_of_floored_reweighting clippedWeight)
open WeakDecomposition (edgeHorizon)
variable {n : ℕ}

def Family (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) : Prop :=
  let W := totalEdgeWeight G w
  ∃ T ≤ edgeHorizon n W, 0 < T ∧
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤
        8*(efg n W : ℝ)*(w e : ℝ)

theorem vertex_family (pos : 0 < n) (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (u v : Fin n → ℝ≥0) (pay : ∀ e, floorAt n ≤ discount u v e)
    (budget : (∑ i, u i) + ∑ i, v i ≤ 1)
    (mass : totalEdgeWeight G (adjusted w u v) ≤ totalEdgeWeight G w) :
    Family G w := by
  obtain ⟨T,cap,positive,X,valid,freq⟩ := edge_uniform_of_floored_reweighting pos G w
    (adjusted w u v) 2 mass (preserve G w u v budget)
    (fun e _ => (bounds pos w u v pay e).2) (fun e => (bounds pos w u v pay e).1)
  refine ⟨T,cap,positive,X,valid,fun e => (freq e).trans_eq ?_⟩
  push_cast
  ring

def flat (n : ℕ) (_ : Fin n) : ℝ≥0 := (n : ℝ≥0)⁻¹

def uniform (w : Fin n × Fin n → ℝ≥0) := adjusted w (flat n) 0

theorem twice_floor (n : ℕ) : 2*floorAt n = (n : ℝ≥0)⁻¹ := by
  rw [floorAt,mul_inv_rev, mul_comm (n : ℝ≥0)⁻¹,← mul_assoc, mul_inv_cancel₀ (by norm_num),one_mul]

theorem flat_family (pos : 0 < n) (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (mass : totalEdgeWeight G (uniform w) ≤ totalEdgeWeight G w) :
    Family G w := by
  refine vertex_family pos G w (flat n) 0 ?_ ?_ mass
  · intro e
    simp only [discount,flat,Pi.zero_apply,add_zero,← twice_floor]
    exact le_mul_of_one_le_left bot_le (by norm_num)
  · simp only [flat,Pi.zero_apply,Finset.sum_const,mul_zero,add_zero,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (mul_inv_cancel₀ (by exact_mod_cast pos.ne' : (n : ℝ≥0) ≠ 0)).le

theorem uniform_eq (w : Fin n × Fin n → ℝ≥0) (e : Fin n × Fin n) :
    uniform w e = if w e ≤ floorAt n then 0 else
      min 1 (max (floorAt n) (2*w e - (n : ℝ≥0)⁻¹)) := by
  have cutoff : 2*w e ≤ (n : ℝ≥0)⁻¹ ↔ w e ≤ floorAt n := by
    rw [← twice_floor]
    exact mul_le_mul_iff_right₀ (by norm_num)
  simp only [uniform,adjusted,VertexDiscountPaths.residual,discount,flat,Pi.zero_apply,add_zero,cutoff]
  split <;> simp

theorem improves (w : Fin n × Fin n → ℝ≥0) (e : Fin n × Fin n) :
    uniform w e ≤ clippedWeight w e := by
  rw [uniform_eq,clippedWeight,TinyEdgePreprocessing.weight,Fintype.card_fin]
  split
  · exact bot_le
  · rename_i active
    unfold floorAt at active
    rw [ite_eq_right active]
    exact min_le_min le_rfl (max_le ((le_of_not_ge active).trans
      (le_mul_of_one_le_left bot_le (by norm_num))) tsub_le_self)

theorem mass_le (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    totalEdgeWeight G (uniform w) ≤ totalEdgeWeight G (clippedWeight w) :=
  Finset.sum_le_sum (fun e _ => improves w e)

end
end DirectedFlowCutGap.VertexDiscountFamily
