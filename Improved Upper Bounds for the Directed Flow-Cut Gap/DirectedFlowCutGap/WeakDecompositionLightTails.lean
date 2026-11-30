import DirectedFlowCutGap.WeakDecompositionLightBudget

/-! For a given cutoff, a small total light mass can be excluded by
the original rounding oracle. A large total light mass pays for rescaling
the retained weights while keeping the same budget. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

noncomputable section

open scoped NNReal BigOperators
open WeakDecomposition
attribute [local instance] Classical.propDecidable

private theorem capped_light_mass {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (d : ℝ≥0) (small : d<1) :
    ((∑ e, lightWeight G (fun e => min 1 (w e)) d e : ℝ≥0) : ℝ)=smallEdgeMass G w d := by
  unfold smallEdgeMass
  rw [NNReal.coe_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  have clipped : actualEdgeWeight G (fun f => min 1 (w f)) e=min 1 (actualEdgeWeight G w e) := by
    by_cases arc : G.Adj e.1 e.2
    · simp only [actualEdgeWeight_of_adj G _ arc]
    · simp only [actualEdgeWeight_of_not_adj G _ arc,min_eq_right zero_le_one]
  rw [lightWeight,clipped]
  have compare : min 1 (actualEdgeWeight G w e)≤d ↔ actualEdgeWeight G w e≤d := by
    rw [min_le_iff]
    simp only [not_le.mpr small,false_or]
  rw [compare]
  by_cases light : actualEdgeWeight G w e≤d
  · have real := NNReal.coe_le_coe.mpr light
    simp only [light,real,ite_true,min_eq_right (light.trans small.le)]
  · have real : ¬(actualEdgeWeight G w e : ℝ)≤d := fun h => light (NNReal.coe_le_coe.mp h)
    simp only [light,real,ite_false,NNReal.coe_zero]

set_option maxHeartbeats 1000000 in
/-- The original budget suffices whenever its rescaling deficit, before
spending the removed light mass, is at most the small-mass oracle allowance. -/
theorem edge_uniform_of_light_budget_deficit_at_scale {n k : ℕ} (hn : 0<n) (nk : n≤k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (deficit :
      let W := totalEdgeWeight G w
      let factor := efg n W
      let capped e := min 1 (w e)
      let d := originalLightCutoff k factor
      let loss := outgoingLightLoss G capped d
      (factor : ℝ)*((totalEdgeWeight G capped : ℝ)-(1-(loss : ℝ))*(W : ℝ))≤1/4) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0<T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 16*α*(w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let factor := efg n W
  let α : ℝ := factor
  let T := smallMassHorizon n k W α
  change ∃ T' ≤ T, 0<T' ∧ ∃ X : Fin T' → Finset (Fin n × Fin n),
    (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
    ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T' : ℝ) ≤ 16*α*(w e : ℝ)
  have oracle : HasEdgeRoundingFactor G w α := efg_bound n W G w rfl
  by_cases positive : 0<factor
  · have apos : 0<α := by
      change (0 : ℝ)<(factor : ℝ)
      exact_mod_cast positive
    let d := originalLightCutoff k factor
    have cut : (d : ℝ)=(4*α*(k : ℝ))⁻¹ := by simp [d,originalLightCutoff,α]
    have hk := hn.trans_le nk
    by_cases small : α*smallEdgeMass G w (4*α*(k : ℝ))⁻¹≤1/4
    · obtain ⟨X,hit,marginal⟩ := edge_family_of_small_mass G w α k (Fintype.card_fin n) hn hk apos oracle small
      refine ⟨T,le_rfl,Nat.zero_lt_succ _,X,hit,fun e => (marginal e).trans ?_⟩
      have nonneg : 0 ≤ α*(w e : ℝ) := mul_nonneg apos.le (w e).coe_nonneg
      linarith
    · let capped (e : Fin n × Fin n) : ℝ≥0 := min 1 (w e)
      let loss := outgoingLightLoss G capped d
      have nd := (originalLightCutoff_bounds nk hk positive).2
      have n_ge : (1 : ℝ)≤n := by exact_mod_cast hn
      have d_le_nd : (d : ℝ)≤(n : ℝ)*(d : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right n_ge d.coe_nonneg
      have d_lt : d<1 := NNReal.coe_lt_coe.mp (lt_of_le_of_lt (d_le_nd.trans nd) (by norm_num))
      have raw_loss : loss≤(n : ℝ≥0)*d := outgoing_light_loss_le G capped d
      have real_loss : (loss : ℝ)≤(n : ℝ)*(d : ℝ) := by exact_mod_cast raw_loss
      have loss_le : (loss : ℝ)≤1 := real_loss.trans (nd.trans (by norm_num))
      have removed := capped_light_mass G w d d_lt
      have cost : (totalEdgeWeight G capped : ℝ)-(1-(loss : ℝ))*(W : ℝ)≤
          ((∑ e, lightWeight G capped d e : ℝ≥0) : ℝ) := by
        have more := lt_of_not_ge small
        rw [← cut,← removed] at more
        exact le_of_lt ((mul_lt_mul_iff_right₀ apos).mp (lt_of_le_of_lt deficit more))
      have budget : totalEdgeWeight G capped≤(1-loss)*W+∑ e,lightWeight G capped d e := by
        apply NNReal.coe_le_coe.mp
        rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_sub (NNReal.coe_le_coe.mp (by simpa using loss_le)),NNReal.coe_one]
        linarith
      exact edge_uniform_of_outgoing_light_budget_at_scale hn nk G w positive budget
  · have zero : α=0 := by
      have h : factor=0 := Nat.eq_zero_of_not_pos positive
      change (factor : ℝ)=0
      exact_mod_cast h
    obtain ⟨Y,hit,cost⟩ := oracle.real_cost_round (fun _ => 1) (fun _ => zero_le_one)
    have zero_card : (Y.card : ℝ)≤0 := by simpa [zero] using cost
    have empty : Y=∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (by exact_mod_cast zero_card))
    subst Y
    exact ⟨1,Nat.succ_le_succ (Nat.zero_le _),Nat.zero_lt_one,fun _ => ∅,fun _ => hit,by simp [zero]⟩

set_option maxHeartbeats 1000000 in
/-- The scale can depend on the number of tails with a light nonzero arc,
even if the total number of positive arcs is quadratic. -/
theorem edge_uniform_of_active_light_tails {n k : ℕ} (hn : 0<n) (nk : n≤k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (size :
      let capped e := min 1 (w e)
      let d := originalLightCutoff k (efg n (totalEdgeWeight G w))
      ((outgoingLightTails G capped d).card : ℝ≥0)*totalEdgeWeight G capped≤k) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0<T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 16*α*(w e : ℝ) := by
  classical
  apply edge_uniform_of_light_budget_deficit_at_scale hn nk
  let W := totalEdgeWeight G w
  let factor := efg n W
  let α : ℝ := factor
  let capped (e : Fin n × Fin n) : ℝ≥0 := min 1 (w e)
  let Wc := totalEdgeWeight G capped
  let d := originalLightCutoff k factor
  let loss := outgoingLightLoss G capped d
  change α*((Wc : ℝ)-(1-(loss : ℝ))*(W : ℝ))≤1/4
  by_cases zero : factor=0
  · have h : α=0 := by simp [α,zero]
    simp [h]
  have hp := Nat.pos_of_ne_zero zero
  have apos : 0<α := by
    change (0 : ℝ)<(factor : ℝ)
    exact_mod_cast hp
  have hk := hn.trans_le nk
  have bounds := originalLightCutoff_bounds nk hk hp
  have raw_loss := outgoing_light_loss_le G capped d
  have real_loss : (loss : ℝ)≤(n : ℝ)*(d : ℝ) := by exact_mod_cast raw_loss
  have loss_le : (loss : ℝ)≤1 := real_loss.trans (bounds.2.trans (by norm_num))
  have mass : Wc≤W := Finset.sum_le_sum fun e _ => min_le_right _ _
  have compare : (1-(loss : ℝ))*(Wc : ℝ)≤(1-(loss : ℝ))*(W : ℝ) :=
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr mass) (sub_nonneg.mpr loss_le)
  have by_tails := outgoing_light_loss_le_active_tails G capped d
  have product : loss*Wc≤(k : ℝ≥0)*d := by
    calc
      _≤(((outgoingLightTails G capped d).card : ℝ≥0)*d)*Wc := mul_le_mul_of_nonneg_right by_tails zero_le
      _=(((outgoingLightTails G capped d).card : ℝ≥0)*Wc)*d := by ring
      _≤_ := mul_le_mul_of_nonneg_right size zero_le
  have prod_real : (loss : ℝ)*(Wc : ℝ)≤(k : ℝ)*(d : ℝ) := by exact_mod_cast product
  have price := (mul_le_mul_of_nonneg_left prod_real apos.le).trans_eq bounds.1
  apply le_trans _ price
  apply mul_le_mul_of_nonneg_left _ apos.le
  nlinarith

end
end DirectedFlowCutGap.ExactFlowCutGap
