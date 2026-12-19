import DirectedFlowCutGap.ExactEdgeVertexComparison
import DirectedFlowCutGap.WeightSelfReduction

/-! Quantitative forms of Theorems 3 and 32. The subpolynomial slack
can be on vertex count or on mass. The two hypotheses are kept separate. -/
namespace DirectedFlowCutGap.ExactFlowCutGap
open scoped NNReal
open WeightSelfReduction
noncomputable section

private theorem vfg_of_residual (n : ℕ) (hn : 1 ≤ n) (W : ℝ≥0)
    (c ε K : ℝ) (hc : 0 ≤ c) (he : 0 < ε) (hk : 0 < K)
    (bound : ∀ m ≤ n, ∀ B : ℝ≥0, (B:ℝ) ≤ (n:ℝ)^(1/(1+c)) →
      (vfg m B : ℝ) ≤ K * (n:ℝ)^(c/(1+c)+ε)) :
    (vfg n W : ℝ) ≤ (5+2*K) * (n:ℝ)^(c/(1+c)+ε) := by
  let A : ℝ := (n:ℝ)^(c/(1+c)+ε)
  let α : ℝ≥0 := ⟨K*A,by unfold A; positivity⟩
  let τ := powerThreshold n c
  have large : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have big : 1 ≤ A := Real.one_le_rpow large (by positivity)
  have slim : (n:ℝ)^(c/(1+c)) ≤ A :=
    Real.rpow_le_rpow_of_exponent_le large (le_add_of_nonneg_right he.le)
  have oracle : BoundedRoundingOracle.{0} n (2 * (n:ℝ≥0) * τ) α := by
    intro U _ _ H z d size budget
    have le := NNReal.coe_le_coe.mpr (budget.trans (powerThreshold_budget n hn c hc))
    rw [NNReal.coe_rpow,NNReal.coe_natCast] at le
    obtain ⟨Y,valid,cost⟩ := vertex_round_at_card H z d
    have compare : (vfg (Fintype.card U) (totalWeight z) : ℝ≥0) ≤ α := by
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_natCast]
      exact bound _ size _ le
    exact ⟨Y,valid,cost.trans (mul_le_mul_of_nonneg_right compare zero_le)⟩
  let k := ⌈(4+2*K)*A⌉₊
  have up : (vfg n W) ≤ k := by
    apply vfg_le
    intro G w _
    have useOracle : BoundedRoundingOracle.{0} (Fintype.card (Fin n))
        (2 * (Fintype.card (Fin n):ℝ≥0) * τ) α := by simpa only [Fintype.card_fin] using oracle
    have round := hasVertexRoundingFactor_of_bounded_oracle G w τ α
      (powerThreshold_pos n hn c) (powerThreshold_le_quarter n hn c hc) useOracle
    have price : ((1 / τ + 2 * α : ℝ≥0) : ℝ) ≤ (k : ℝ) := by
      apply le_trans _ (Nat.le_ceil ((4+2*K)*A))
      rw [NNReal.coe_add,NNReal.coe_mul (2:ℝ≥0) α]
      simp only [τ,powerThreshold,one_div_one_div,NNReal.coe_mul,
        NNReal.coe_ofNat,NNReal.coe_rpow,NNReal.coe_natCast]
      change 4 * (n:ℝ)^(c/(1+c)) + 2*(K*A) ≤ _
      linarith
    refine ⟨Nat.cast_nonneg _,fun d => ?_⟩
    obtain ⟨X,valid,cost⟩ := round.round d
    exact ⟨X,valid,cost.trans (mul_le_mul_of_nonneg_right price (NNReal.coe_nonneg _))⟩
  have cap : (k:ℝ) < (4+2*K)*A + 1 := Nat.ceil_lt_add_one (mul_nonneg (by positivity) (zero_le_one.trans big))
  change _ ≤ (5+2*K)*A
  exact (Nat.cast_le.mpr up).trans (by linarith)

theorem theorem3 (c : ℝ) (hc : 0 ≤ c)
    (weight : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, ∀ B : ℝ≥0,
      (vfg m B : ℝ) ≤ K * (m : ℝ)^δ * (B : ℝ)^c) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ W : ℝ≥0,
      (vfg n W : ℝ) ≤ C * (n:ℝ)^(c/(1+c)+ε) := by
  intro ε he
  obtain ⟨K,hk,bound⟩ := weight ε he
  refine ⟨5+2*K,by positivity,fun n hn W => vfg_of_residual n hn W c ε K hc he hk ?_⟩
  intro m size B mass
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply (bound m B).trans
  calc
    _ ≤ K * (n:ℝ)^ε * ((n:ℝ)^(1/(1+c)))^c := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul hn'.le,show 1/(1+c)*c = c/(1+c) by ring,
        Real.rpow_add hn']
      ring

theorem theorem32 (c : ℝ) (hc : 0 ≤ c)
    (weight : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, ∀ B : ℝ≥0,
      (vfg m B : ℝ) ≤ K * (B : ℝ)^(c+δ)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ W : ℝ≥0,
      (vfg n W : ℝ) ≤ C * (n:ℝ)^(c/(1+c)+ε) := by
  intro ε he
  obtain ⟨K,hk,bound⟩ := weight (ε*(1+c)) (by positivity)
  refine ⟨5+2*K,by positivity,fun n hn W => vfg_of_residual n hn W c ε K hc he hk ?_⟩
  intro m _ B mass
  apply (bound m B).trans
  apply mul_le_mul_of_nonneg_left _ hk.le
  have reindex : 1/(1+c)*(c+ε*(1+c)) = c/(1+c)+ε := by
    field_simp
  rw [← reindex,Real.rpow_mul (by positivity : (0:ℝ) ≤ n)]
  exact Real.rpow_le_rpow (NNReal.coe_nonneg _) mass (by positivity)

end
end DirectedFlowCutGap.ExactFlowCutGap
