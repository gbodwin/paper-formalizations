import DirectedFlowCutGap.WeakDecompositionWeightScaledHorizon
import DirectedFlowCutGap.WeakDecompositionCriticalBudgets
import DirectedFlowCutGap.UniformShortBlocks

/-! An edge whose allowed marginal is at least one can be included in every
cut. Deleting all such edges before building the family can reduce both the
arc count and the total fractional weight that govern its size. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal ENNReal BigOperators
open WeakDecomposition

noncomputable section

def heavyEdges {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (loss : ℝ) :
    Finset (Fin n × Fin n) := by
  classical
  exact (graphEdges G).filter (fun e => 1 ≤ loss * (w e : ℝ))

theorem mem_heavyEdges {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (loss : ℝ) (e : Fin n × Fin n) :
    e ∈ heavyEdges G w loss ↔ e ∈ graphEdges G ∧ 1 ≤ loss * (w e : ℝ) := by
  classical
  exact Finset.mem_filter

private theorem restore_heavy_edges {n T : Nat} (positive : 0 < T)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (loss : ℝ)
    (Y : Fin T → Finset (Fin n × Fin n))
    (ok : let H := edgeDeletedGraph G (heavyEdges G w loss)
      ∀ i, Y i ⊆ graphEdges H ∧ IsIntegralEdgeCut H (Y i) (edgeThresholdDemands H w))
    (marginal : ∀ e, ((Finset.univ.filter fun i => e ∈ Y i).card : ℝ)/(T : ℝ) ≤ loss*(w e : ℝ)) :
    let X := fun i => Y i ∪ heavyEdges G w loss
    (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
    ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ loss*(w e : ℝ) := by
  classical
  let heavy := heavyEdges G w loss
  let H := edgeDeletedGraph G heavy
  have residual_subset : graphEdges H ⊆ graphEdges G := by
    intro e present
    exact (mem_graphEdges G e).mpr ((mem_graphEdges H e).mp present).1
  refine ⟨?_, ?_⟩
  · intro i
    refine ⟨Finset.union_subset ((ok i).1.trans residual_subset)
      (fun e present => ((mem_heavyEdges G w loss e).mp present).1),?_⟩
    intro s t far p
    by_cases hit : ∃ e ∈ p.edges, e ∈ heavy
    · obtain ⟨e,onPath,removed⟩ := hit
      exact ⟨e,onPath,Finset.mem_union_right _ removed⟩
    · have avoids : p.EdgeAvoids heavy := fun e onPath removed => hit ⟨e,onPath,removed⟩
      have stillFar : (s,t) ∈ edgeThresholdDemands H w := by
        change (1 : ℝ≥0∞) ≤ edgeDistance H w s t
        change (1 : ℝ≥0∞) ≤ edgeDistance G w s t at far
        rw [← ENNReal.coe_one, coe_le_edgeDistance_iff] at far ⊢
        intro q
        exact far q.forgetEdgeDeletion
      obtain ⟨e,onPath,selected⟩ := (ok i).2 s t stillFar (p.liftEdgeAvoiding heavy avoids)
      exact ⟨e,onPath,Finset.mem_union_left _ selected⟩
  · intro e
    by_cases removed : e ∈ heavy
    · have count : (Finset.univ.filter fun i : Fin T => e ∈ Y i ∪ heavy).card ≤ T :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      have unit : ((Finset.univ.filter fun i : Fin T => e ∈ Y i ∪ heavy).card : ℝ)/(T : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr positive)).mpr (by exact_mod_cast count)
      exact unit.trans ((mem_heavyEdges G w loss e).mp removed).2
    · change e ∉ heavyEdges G w loss at removed
      simp only [Finset.mem_union,removed,or_false]
      exact marginal e


/-- The uniform family is sized using the graph left after deleting the edges
whose original allowed marginal is at least one. The lifted cuts retain the
original threshold demands and the marginal bound at the original factor. -/
theorem edge_uniform_after_deleting_heavy {n : ℕ} (hn : 0 < n)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let α : ℝ := efg n (totalEdgeWeight G w)
    let H := edgeDeletedGraph G (heavyEdges G w (16*α))
    let W := totalEdgeWeight H w
    let U := totalEdgeWeight H (fun e => min 1 (w e))
    let k := min (max 1 (positiveArcs H w).card) (n*max 1 ⌈(U : ℝ)⌉₊)
    ∃ T ≤ smallMassHorizon n k W (efg n W), 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 16*α*(w e : ℝ) := by
  classical
  let α : ℝ := efg n (totalEdgeWeight G w)
  let heavy := heavyEdges G w (16*α)
  let H := edgeDeletedGraph G heavy
  have residual_subset : graphEdges H ⊆ graphEdges G := by
    intro e present
    exact (mem_graphEdges G e).mpr ((mem_graphEdges H e).mp present).1
  have weight_le : totalEdgeWeight H w ≤ totalEdgeWeight G w :=
    Finset.sum_le_sum_of_subset residual_subset
  have factor_le : (efg n (totalEdgeWeight H w) : ℝ) ≤ α := by
    change (efg n (totalEdgeWeight H w) : ℝ) ≤ (efg n (totalEdgeWeight G w) : ℝ)
    exact_mod_cast efg_mono_weight hn weight_le
  obtain ⟨T,horizon,positive,Y,valid,marginal⟩ := edge_uniform_weight_scaled_horizon hn H w
  have cost (e : Fin n × Fin n) :
      ((Finset.univ.filter fun i : Fin T => e ∈ Y i).card : ℝ)/(T : ℝ) ≤ 16*α*(w e : ℝ) :=
    (marginal e).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left factor_le (by norm_num)) (w e).coe_nonneg)
  obtain ⟨lifted, paid⟩ := restore_heavy_edges positive G w (16*α) Y valid cost
  exact ⟨T, horizon, positive, fun i => Y i ∪ heavy, lifted, paid⟩

/-- If the paid heavy edges free enough budget for the scaled residual,
the original factor controls a near-linear uniform family. The required
freed weight is the original total divided by the precision plus one. -/
theorem edge_uniform_factor_scaled_after_deleting_heavy {n multiplier : Nat}
    (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (unit : 1 ≤ totalEdgeWeight G w)
    (remaining : let W := totalEdgeWeight G w
      let a := efg n W
      let H := edgeDeletedGraph G (heavyEdges G w (8*(a : ℝ)))
      totalEdgeWeight H w ≤ W / budgetScale (a*multiplier)) :
    let W := totalEdgeWeight G w
    let a := efg n W
    ∃ T ≤ factorScaledEdgeHorizon n multiplier W, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 8*(a : ℝ)*(w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let a := efg n W
  let k := a * multiplier
  let heavy := heavyEdges G w (8*(a : ℝ))
  let H := edgeDeletedGraph G heavy
  let U := totalEdgeWeight H w
  let T := factorScaledEdgeHorizon n multiplier U
  have hn : 0 < n := by omega
  have active : 0 < a := efg_pos_of_big_budget vertices unit
  have kPos : 0 < k := Nat.mul_pos active positive
  have scalePos : 0 < budgetScale k := by
    have kReal : 0 < (k : ℝ≥0) := by exact_mod_cast kPos
    unfold budgetScale
    positivity
  have processedBudget : totalEdgeWeight H (budgetReweight k w) ≤ W := by
    have scaled : U * budgetScale k ≤ W := (le_div_iff₀ scalePos).mp remaining
    exact (budgetReweight_total k H w).trans (by rwa [mul_comm])
  have oracle : HasEdgeRoundingFactor H (budgetReweight k w) (a : ℝ) :=
    efg_round_atMost hn H (budgetReweight k w) processedBudget
  have bounded : a ≤ n := (efg_le_path_length n W).trans (Nat.sub_le ..)
  obtain ⟨Y, valid, marginal⟩ := edge_uniform_of_certified_factor_scale hn positive active bounded le_rfl H w oracle
  have residual : U ≤ W := by
    apply Finset.sum_le_sum_of_subset
    intro e present
    exact (mem_graphEdges G e).mpr ((mem_graphEdges H e).mp present).1
  have nonempty : 0 < T := factorScaledEdgeHorizon_pos n multiplier U
  obtain ⟨lifted, liftedMarginal⟩ := restore_heavy_edges nonempty G w (8*(a : ℝ)) Y valid marginal
  exact ⟨T, factorScaledEdgeHorizon_mono hn positive residual, nonempty, fun i => Y i ∪ heavy,
    lifted, liftedMarginal⟩

/-- It suffices for the paid heavy edges to carry this fraction of the
original total. Every one of them can appear in every member of the family. -/
theorem edge_uniform_factor_scaled_of_paid_weight {n multiplier : Nat}
    (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (unit : 1 ≤ totalEdgeWeight G w)
    (paidWeight : let W := totalEdgeWeight G w
      let a := efg n W
      W / (((a*multiplier : Nat) : ℝ≥0)+1) ≤ ∑ e ∈ heavyEdges G w (8*(a : ℝ)), w e) :
    let W := totalEdgeWeight G w
    let a := efg n W
    ∃ T ≤ factorScaledEdgeHorizon n multiplier W, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 8*(a : ℝ)*(w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let a := efg n W
  let k := a * multiplier
  let heavy := heavyEdges G w (8*(a : ℝ))
  let H := edgeDeletedGraph G heavy
  have kPos : 0 < k := Nat.mul_pos (efg_pos_of_big_budget vertices unit) positive
  have deleted : graphEdges H = (graphEdges G).filter (fun e => e ∉ heavy) := by
    ext e
    rw [Finset.mem_filter, mem_graphEdges, mem_graphEdges]
    rfl
  have paid : (graphEdges G).filter (fun e => e ∈ heavy) = heavy := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun present => ⟨((mem_heavyEdges G w (8*(a : ℝ)) e).mp present).1, present⟩⟩
  have mass : (∑ e ∈ heavy, w e) + totalEdgeWeight H w = W := by
    change _ + (∑ e ∈ graphEdges H, w e) = ∑ e ∈ graphEdges G, w e
    rw [deleted]
    have partition := Finset.sum_filter_add_sum_filter_not (graphEdges G) (fun e => e ∈ heavy) w
    rwa [paid] at partition
  have massR := congrArg ((↑) : ℝ≥0 → ℝ) mass
  rw [NNReal.coe_add] at massR
  have paidR : (W : ℝ) / ((k : ℝ)+1) ≤ ((∑ e ∈ heavy, w e : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
      NNReal.coe_le_coe.mpr paidWeight
  apply edge_uniform_factor_scaled_after_deleting_heavy vertices positive G w unit
  apply NNReal.coe_le_coe.mp
  change (totalEdgeWeight H w : ℝ) ≤ ((W / budgetScale k : ℝ≥0) : ℝ)
  linarith [budgetScale_gap kPos W]

/-- Check the actual transformed residual factor after paying every edge
whose marginal cap is at least one. The factor slack affects the marginal
cap without increasing the horizon. -/
theorem edge_uniform_factor_scaled_of_actual_paid_residual {n multiplier slack : Nat}
    (vertices : 2 ≤ n) (positive : 0 < multiplier) (slackPositive : 0 < slack)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (unit : 1 ≤ totalEdgeWeight G w)
    (stable : let W := totalEdgeWeight G w
      let a := efg n W
      let H := edgeDeletedGraph G (heavyEdges G w (8 * (slack : ℝ) * (a : ℝ)))
      efg n (totalEdgeWeight H (budgetReweight (a * multiplier) w)) ≤ slack * a) :
    let W := totalEdgeWeight G w
    let a := efg n W
    ∃ T ≤ factorScaledEdgeHorizon n multiplier W, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
          8 * (slack : ℝ) * (a : ℝ) * (w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let a := efg n W
  let loss : ℝ := 8 * (slack : ℝ) * (a : ℝ)
  let H := edgeDeletedGraph G (heavyEdges G w loss)
  let U := totalEdgeWeight H w
  let q := budgetReweight (a * multiplier) w
  let b := max a (efg n (totalEdgeWeight H q))
  let T := factorScaledEdgeHorizon n multiplier U
  have hn : 0 < n := by omega
  have active : 0 < a := efg_pos_of_big_budget vertices unit
  have aLe : a ≤ n := (efg_le_path_length n W).trans (Nat.sub_le ..)
  have baseBound : a ≤ slack * a := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right a slackPositive
  have bound : b ≤ slack * a := max_le baseBound stable
  have oracle : HasEdgeRoundingFactor H q (b : ℝ) :=
    WeakDecomposition.edge_factor_mono (efg_bound n _ H q rfl)
      (by exact_mod_cast le_max_right a (efg n (totalEdgeWeight H q)))
  obtain ⟨Y, valid, marginal⟩ :=
    edge_uniform_of_certified_factor_scale hn positive active aLe (le_max_left a _) H w oracle
  have boundR : (b : ℝ) ≤ (slack : ℝ) * (a : ℝ) := by exact_mod_cast bound
  have paid (e : Fin n × Fin n) :
      ((Finset.univ.filter fun i : Fin T => e ∈ Y i).card : ℝ) / (T : ℝ) ≤ loss * (w e : ℝ) :=
    (marginal e).trans (by
      dsimp only [loss]
      calc
        _ ≤ 8 * ((slack : ℝ) * (a : ℝ)) * (w e : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left boundR (by norm_num)) (w e).coe_nonneg
        _ = _ := by ring)
  have residual : U ≤ W := Finset.sum_le_sum_of_subset fun e present =>
    (mem_graphEdges G e).mpr ((mem_graphEdges H e).mp present).1
  have nonempty : 0 < T := factorScaledEdgeHorizon_pos n multiplier U
  obtain ⟨lifted, liftedMarginal⟩ := restore_heavy_edges nonempty G w loss Y valid paid
  exact ⟨T, factorScaledEdgeHorizon_mono hn positive residual, nonempty,
    fun i => Y i ∪ heavyEdges G w loss, lifted, liftedMarginal⟩

/-- The transformed residual total is the scale times the weight of exactly
the arcs that are neither paid nor below the reweighting cutoff. -/
theorem budgetReweight_paid_residual_total {n : Nat} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (loss : ℝ) (k : Nat) :
    let P := heavyEdges G w loss
    let q := ((n : ℝ≥0) * ((k : ℝ≥0) + 1))⁻¹
    totalEdgeWeight (edgeDeletedGraph G P) (budgetReweight k w) =
      budgetScale k * ∑ e ∈ (graphEdges G).filter (fun e => e ∉ P ∧ q < w e), w e := by
  classical
  let P := heavyEdges G w loss
  let H := edgeDeletedGraph G P
  let q := ((n : ℝ≥0) * ((k : ℝ≥0) + 1))⁻¹
  have residual : graphEdges H = (graphEdges G).filter (fun e => e ∉ P) := by
    ext e
    rw [Finset.mem_filter, mem_graphEdges, mem_graphEdges]
    rfl
  change (∑ e ∈ graphEdges H, budgetReweight k w e) =
    budgetScale k * ∑ e ∈ (graphEdges G).filter (fun e => e ∉ P ∧ q < w e), w e
  rw [residual, ← Finset.filter_filter, Finset.mul_sum]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases paid : e ∈ P
  · simp [paid]
  · simp only [paid, not_false_eq_true, ite_true]
    change (if w e ≤ q then 0 else budgetScale k * w e) =
      (if q < w e then budgetScale k * w e else 0)
    by_cases tiny : w e ≤ q
    · rw [ite_eq_left tiny, ite_eq_right (not_lt_of_ge tiny)]
    · rw [ite_eq_right tiny, ite_eq_left (lt_of_not_ge tiny)]

/-- The budget guard counts the union of paid arcs and arcs dropped by the
cutoff. Its threshold is the original total divided by the precision plus one. -/
theorem paid_residual_budget_iff {n k : Nat} (positive : 0 < k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (loss : ℝ) :
    let P := heavyEdges G w loss
    let cutoff := ((n : ℝ≥0) * ((k : ℝ≥0) + 1))⁻¹
    let W := totalEdgeWeight G w
    totalEdgeWeight (edgeDeletedGraph G P) (budgetReweight k w) ≤ W ↔
      W / ((k : ℝ≥0) + 1) ≤
        ∑ e ∈ (graphEdges G).filter (fun e => e ∈ P ∨ w e ≤ cutoff), w e := by
  classical
  let P := heavyEdges G w loss
  let cutoff := ((n : ℝ≥0) * ((k : ℝ≥0) + 1))⁻¹
  let W := totalEdgeWeight G w
  let kept := (graphEdges G).filter (fun e => e ∉ P ∧ cutoff < w e)
  let dropped := (graphEdges G).filter (fun e => e ∈ P ∨ w e ≤ cutoff)
  have partition : (∑ e ∈ kept, w e) + (∑ e ∈ dropped, w e) = W := by
    simpa only [kept, dropped, W, totalEdgeWeight, not_and_or, not_not, not_lt] using
      Finset.sum_filter_add_sum_filter_not (graphEdges G) (fun e => e ∉ P ∧ cutoff < w e) w
  have balance := congrArg ((↑) : ℝ≥0 → ℝ) partition
  rw [NNReal.coe_add] at balance
  have scalePos : 0 < budgetScale k := by
    have kPos : 0 < (k : ℝ≥0) := by exact_mod_cast positive
    unfold budgetScale
    positivity
  have gap : (W : ℝ) - ((W / budgetScale k : ℝ≥0) : ℝ) =
      ((W / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
      budgetScale_gap positive W
  have actual : totalEdgeWeight (edgeDeletedGraph G P) (budgetReweight k w) =
      budgetScale k * ∑ e ∈ kept, w e := budgetReweight_paid_residual_total G w loss k
  change totalEdgeWeight (edgeDeletedGraph G P) (budgetReweight k w) ≤ W ↔
    W / ((k : ℝ≥0) + 1) ≤ ∑ e ∈ dropped, w e
  rw [actual, mul_comm (budgetScale k), ← le_div_iff₀ scalePos]
  constructor <;> intro inequality <;> apply NNReal.coe_le_coe.mp <;>
    linarith only [NNReal.coe_le_coe.mpr inequality, balance, gap]

/-- Paid arcs and residual arcs dropped by the cutoff jointly free budget.
Counting their union gives the original factor with marginal constant eight. -/
theorem edge_uniform_factor_scaled_of_paid_or_tiny_weight {n multiplier : Nat}
    (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (unit : 1 ≤ totalEdgeWeight G w)
    (dropWeight : let W := totalEdgeWeight G w
      let a := efg n W
      let k := a * multiplier
      let P := heavyEdges G w (8 * (a : ℝ))
      let cutoff := ((n : ℝ≥0) * ((k : ℝ≥0) + 1))⁻¹
      W / ((k : ℝ≥0) + 1) ≤
        ∑ e ∈ (graphEdges G).filter (fun e => e ∈ P ∨ w e ≤ cutoff), w e) :
    let W := totalEdgeWeight G w
    let a := efg n W
    ∃ T ≤ factorScaledEdgeHorizon n multiplier W, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
          8 * (a : ℝ) * (w e : ℝ) := by
  let W := totalEdgeWeight G w
  let a := efg n W
  let k := a * multiplier
  let H := edgeDeletedGraph G (heavyEdges G w (8 * (a : ℝ)))
  have kPos : 0 < k := Nat.mul_pos (efg_pos_of_big_budget vertices unit) positive
  have budget : totalEdgeWeight H (budgetReweight k w) ≤ W :=
    (paid_residual_budget_iff kPos G w (8 * (a : ℝ))).mpr dropWeight
  have stable : efg n (totalEdgeWeight H (budgetReweight k w)) ≤ a :=
    efg_mono_weight (by omega) budget
  have guarded := edge_uniform_factor_scaled_of_actual_paid_residual
    (slack := 1) vertices positive Nat.one_pos G w unit
  simp only [Nat.cast_one, mul_one, Nat.one_mul] at guarded
  exact guarded stable

/-- Only blocks with a reachable original-weight demand need a rounding
certificate. Blocks without such a demand contribute the empty cut. -/
theorem edge_uniform_factor_scaled_of_certified_paid_components {n multiplier slack : Nat}
    (vertices : 2 ≤ n) (positive : 0 < multiplier) (slackPositive : 0 < slack)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (unit : 1 ≤ totalEdgeWeight G w)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (label : Fin n → ι)
    (same : let a := efg n (totalEdgeWeight G w)
      let H := edgeDeletedGraph G (heavyEdges G w (8 * (slack : ℝ) * (a : ℝ)))
      ∀ ⦃s t⦄, H.Adj s t → label s = label t)
    (certificate : let W := totalEdgeWeight G w
      let a := efg n W
      let H := edgeDeletedGraph G (heavyEdges G w (8 * (slack : ℝ) * (a : ℝ)))
      ∀ i, let B := restrictEdges H (Finset.univ.filter (fun e => label e.1 = i))
      (∃ s t, (s,t) ∈ edgeThresholdDemands B w ∧ Nonempty (SimplePath B s t)) →
        HasEdgeRoundingFactor B (budgetReweight (a * multiplier) w) ((slack * a : Nat) : ℝ)) :
    let W := totalEdgeWeight G w
    let a := efg n W
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        8 * (slack : ℝ) * (a : ℝ) * (w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let a := efg n W
  let b := slack * a
  let loss : ℝ := 8 * (slack : ℝ) * (a : ℝ)
  let H := edgeDeletedGraph G (heavyEdges G w loss)
  let blocks (i : ι) : Finset (Fin n × Fin n) := Finset.univ.filter fun e => label e.1 = i
  let B (i : ι) := restrictEdges H (blocks i)
  let q := budgetReweight (a * multiplier) w
  let T := factorScaledEdgeHorizon n multiplier W
  have hn : 0 < n := by omega
  have ht : 0 < T := factorScaledEdgeHorizon_pos n multiplier W
  have active : 0 < a := efg_pos_of_big_budget vertices unit
  have aLe : a ≤ n := (efg_le_path_length n W).trans (Nat.sub_le ..)
  have aLeB : a ≤ b := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right a slackPositive
  have cover (s t : Fin n) (_ : (s,t) ∈ edgeThresholdDemands H w) (path : SimplePath H s t) :
      ∃ i, path.edges ⊆ blocks i := by
    refine ⟨label s, ?_⟩
    have stays (i : Fin (path.edgeLength+1)) : label (path.vertex i) = label s := by
      induction i using Fin.induction with
      | zero => rw [path.source_eq]
      | succ i earlier => exact (same (path.adjacent i)).symm.trans earlier
    intro e inPath
    obtain ⟨i,rfl⟩ := (path.mem_edges e).mp inPath
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, stays i.castSucc⟩
  have overlap (e : Fin n × Fin n) (_ : e ∈ graphEdges H) (_ : 0 < w e) :
      (Finset.univ.filter fun i => e ∈ graphEdges (B i)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have owner (k : ι) (member : k ∈ Finset.univ.filter fun i => e ∈ graphEdges (B i)) :
        label e.1 = k :=
      (Finset.mem_filter.mp ((mem_graphEdges (B k) e).mp (Finset.mem_filter.mp member).2).2).2
    exact (owner i hi).symm.trans (owner j hj)
  have localFamily (i : ι) : ∃ Y : Fin T → Finset (Fin n × Fin n),
      (∀ t, Y t ⊆ graphEdges (B i) ∧ IsIntegralEdgeCut (B i) (Y t) (edgeThresholdDemands (B i) w)) ∧
      ∀ e, ((Finset.univ.filter fun t => e ∈ Y t).card : ℝ) / (T : ℝ) ≤ loss * (w e : ℝ) := by
    by_cases reachable : ∃ s t, (s,t) ∈ edgeThresholdDemands (B i) w ∧ Nonempty (SimplePath (B i) s t)
    case neg =>
      refine ⟨fun _ => ∅, fun _ => ⟨Finset.empty_subset _, ?_⟩, ?_⟩
      · intro s t far path
        exact (reachable ⟨s,t,far,⟨path⟩⟩).elim
      · intro e
        simp
        dsimp only [loss]
        positivity
    have weightBound : totalEdgeWeight (B i) w ≤ W := by
      apply Finset.sum_le_sum_of_subset
      intro e member
      have still : e ∈ graphEdges H :=
        (mem_graphEdges H e).mpr ((mem_graphEdges (B i) e).mp member).1
      exact (mem_graphEdges G e).mpr ((mem_graphEdges H e).mp still).1
    have oracle : HasEdgeRoundingFactor (B i) q (b : ℝ) := certificate i reachable
    obtain ⟨Y, valid, marginal⟩ :=
      edge_uniform_of_certified_factor_scale_atMost hn positive active aLe aLeB (B i) w weightBound oracle
    refine ⟨Y, valid, fun e => (marginal e).trans_eq ?_⟩
    dsimp only [b, loss]
    rw [Nat.cast_mul]
    ring
  obtain ⟨Y, valid, marginal⟩ :=
    UniformShortBlocks.joinAligned ht H w loss (by dsimp only [loss]; positivity)
      blocks overlap cover localFamily
  have each (t : Fin T) : Y t ⊆ graphEdges H ∧ IsIntegralEdgeCut H (Y t) (edgeThresholdDemands H w) := by
    apply valid
    unfold familyLaw
    exact (PMF.mem_support_map_iff Y _ _).mpr ⟨t, by simp, rfl⟩
  have count (e : Fin n × Fin n) :
      ((Finset.univ.filter fun t => e ∈ Y t).card : ℝ) / (T : ℝ) ≤ loss * (w e : ℝ) := by
    simpa only [familyLaw_marginal, Nat.cast_one, one_mul] using marginal e
  obtain ⟨lifted, liftedMarginal⟩ := restore_heavy_edges ht G w loss Y each count
  exact ⟨fun i => Y i ∪ heavyEdges G w loss, lifted, liftedMarginal⟩

/-- After paying the heavy edges, a weak-component label lets each remaining
block use its own transformed factor. Align the block cuts at the common
original-budget horizon before restoring the paid edges. -/
theorem edge_uniform_factor_scaled_of_paid_components {n multiplier slack : Nat}
    (vertices : 2 ≤ n) (positive : 0 < multiplier) (slackPositive : 0 < slack)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (unit : 1 ≤ totalEdgeWeight G w)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (label : Fin n → ι)
    (same : let a := efg n (totalEdgeWeight G w)
      let H := edgeDeletedGraph G (heavyEdges G w (8 * (slack : ℝ) * (a : ℝ)))
      ∀ ⦃s t⦄, H.Adj s t → label s = label t)
    (stable : let W := totalEdgeWeight G w
      let a := efg n W
      let H := edgeDeletedGraph G (heavyEdges G w (8 * (slack : ℝ) * (a : ℝ)))
      ∀ i, efg n (totalEdgeWeight
        (restrictEdges H (Finset.univ.filter (fun e => label e.1 = i)))
        (budgetReweight (a * multiplier) w)) ≤ slack * a) :
    let W := totalEdgeWeight G w
    let a := efg n W
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        8 * (slack : ℝ) * (a : ℝ) * (w e : ℝ) := by
  apply edge_uniform_factor_scaled_of_certified_paid_components vertices positive slackPositive G w unit label same
  dsimp only
  intro i _
  exact WeakDecomposition.edge_factor_mono (efg_bound n _ _ _ rfl) (Nat.cast_le.mpr (stable i))

/-- At slack one it suffices to compare each transformed component budget
with the original total, even if the combined transformed total is larger. -/
theorem edge_uniform_factor_scaled_of_paid_component_budgets {n multiplier : Nat}
    (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (unit : 1 ≤ totalEdgeWeight G w)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (label : Fin n → ι)
    (same : let a := efg n (totalEdgeWeight G w)
      let H := edgeDeletedGraph G (heavyEdges G w (8 * (a : ℝ)))
      ∀ ⦃s t⦄, H.Adj s t → label s = label t)
    (budgets : let W := totalEdgeWeight G w
      let a := efg n W
      let H := edgeDeletedGraph G (heavyEdges G w (8 * (a : ℝ)))
      ∀ i, totalEdgeWeight (restrictEdges H (Finset.univ.filter (fun e => label e.1 = i)))
        (budgetReweight (a * multiplier) w) ≤ W) :
    let W := totalEdgeWeight G w
    let a := efg n W
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤ 8 * (a : ℝ) * (w e : ℝ) := by
  have guarded := edge_uniform_factor_scaled_of_paid_components
    (slack := 1) vertices positive Nat.one_pos G w unit label
  simp only [Nat.cast_one, mul_one, Nat.one_mul] at guarded
  exact guarded same fun i => efg_mono_weight (by omega) (budgets i)

end
end DirectedFlowCutGap.ExactFlowCutGap
