import DirectedFlowCutGap.RealPriceHorizon

/-! The protected-price argument for real weights works at any factor
satisfying the all-cost bound, including zero. -/
namespace DirectedFlowCutGap.RealProtectedPrice
open scoped NNReal
open RealCutPriceLaw (Feasible)
open ForbiddenReach (Covers restore)
open ForbiddenPriceMass (Round penalize)

noncomputable section
variable {n : ℕ}

def Good (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (X : Finset (Fin n × Fin n)) :=
  X ⊆ graphEdges G ∧ IsIntegralEdgeCut G X (edgeThresholdDemands G w)

def goal (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (a : ℝ) (e : Fin n × Fin n) :=
  a * (actualEdgeWeight G w e : ℝ)

def tiny (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (a : ℝ) (k : ℕ) :=
  Finset.univ.filter fun e => goal G w a e < (k : ℝ)⁻¹

variable {G : Digraph (Fin n)} {w : Fin n × Fin n → ℝ≥0} {f : ℝ} {k : ℕ}
  {C : Finset (Fin n × Fin n)}

theorem priced (oracle : HasEdgeRoundingFactor G w f)
    (cover : Covers G (tiny G w (2*f) k) C)
    (light : f * (∑ e ∈ C, (actualEdgeWeight G w e : ℝ)) ≤ 1/2) :
    Feasible (Good G w) (goal G w (2*f)) k := by
  let u (e : Fin n × Fin n) := (actualEdgeWeight G w e : ℝ)
  let B := tiny G w (2*f) k
  have round : Round (Good G w) u f := oracle.real_cost_round
  have small : f * (∑ e ∈ C, u e) < 1 := lt_of_le_of_lt light (by norm_num)
  have fits : f * (1 + 2*f*∑ e ∈ C, u e) ≤ 2*f := by
    have paid := mul_le_mul_of_nonneg_left light oracle.nonneg
    dsimp only [u]
    linarith only [paid]
  intro c hc
  obtain ⟨X,⟨⟨edges,hit⟩,safe⟩,cost⟩ :=
    penalize round C (a:=2*f) small fits (fun e => (actualEdgeWeight G w e).coe_nonneg) c hc
  refine ⟨X \ B,⟨Finset.sdiff_subset.trans edges,restore cover safe hit⟩,?_,?_⟩
  · intro e member
    exact le_of_not_gt (fun bad => (Finset.mem_sdiff.mp member).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩))
  · refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun e _ _ => hc e)).trans (cost.trans_eq ?_)
    rw [mwPotential,mwPotential,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    unfold goal u
    ring

theorem of_size (oracle : HasEdgeRoundingFactor G w f) (pos : 0 < k)
    (cover : Covers G (tiny G w (2*f) k) C) (sub : C ⊆ tiny G w (2*f) k)
    (few : C.card ≤ k) : Feasible (Good G w) (goal G w (2*f)) k := by
  apply priced oracle cover
  have charge : 2*f*(∑ e ∈ C, (actualEdgeWeight G w e : ℝ)) ≤ 1 := calc
    _ = ∑ e ∈ C, goal G w (2*f) e := by rw [Finset.mul_sum]; rfl
    _ ≤ ∑ _e ∈ C, (k : ℝ)⁻¹ :=
      Finset.sum_le_sum fun e he => (Finset.mem_filter.mp (sub he)).2.le
    _ = (C.card : ℝ)/k := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_iff₀ (Nat.cast_pos.mpr pos)).mpr (by simpa using (Nat.cast_le (α:=ℝ)).mpr few)
  linarith

end
end DirectedFlowCutGap.RealProtectedPrice
