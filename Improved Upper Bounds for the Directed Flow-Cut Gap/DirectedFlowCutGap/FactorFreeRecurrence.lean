import DirectedFlowCutGap.SupportPriceOracle

/-! Fix the number of rounds using the floor, independently of the
rounding factor. Scaling the learning rate by the same factor as the
denominator leaves every price and cut unchanged. -/
namespace DirectedFlowCutGap.FactorFreeRecurrence

open scoped NNRat BigOperators
open RationalWeakFamily (History run runFloored runFloored_spec edgeRounds edgeRounds_pos
  edge_floor_horizon_le penalizedCosts)

variable {E : Type} [DecidableEq E]

def play (w : E → ℚ≥0) (N : ℕ) (W : ℚ≥0) (next : (E → ℚ≥0) → Finset E) : History E :=
  run (fun e => max ((N : ℚ≥0)⁻¹) (w e)) 1 ((2*(N : ℚ≥0))⁻¹) next (edgeRounds N W)

theorem rescale (u : E → ℚ≥0) (a r : ℚ≥0) (pos : 0 < a)
    (next : (E → ℚ≥0) → Finset E) (T : ℕ) :
    run u 1 r next T = run u a (r*a) next T := by
  have same (e : E) : r / (u e * 1) = r*a / (u e * a) := by
    rw [mul_one,mul_div_mul_right _ _ pos.ne']
  induction T with
  | zero => rfl
  | succ t ih => simp only [run,ih,same]

theorem play_length (w : E → ℚ≥0) (N : ℕ) (W : ℚ≥0)
    (next : (E → ℚ≥0) → Finset E) :
    (play w N W next).cuts.length = edgeRounds N W := RationalWeakFamily.run_length ..

variable [Fintype E]

theorem play_spec (w : E → ℚ≥0) {N : ℕ} (pos : 0 < N) (W a : ℚ≥0)
    (card : Fintype.card E ≤ N*N) (mass : (∑ e, w e) ≤ 2*W)
    (floor : ∀ e, 0 < w e → (N : ℚ≥0)⁻¹ ≤ w e) (one : 1 ≤ a)
    (P : Finset E → Prop) (oracle next : (E → ℚ≥0) → Finset E)
    (agrees : next = oracle ∘ penalizedCosts w a)
    (rational : ∀ c : E → ℚ≥0, P (oracle c) ∧ (∑ e ∈ oracle c, c e) ≤ a * ∑ e, c e*w e)
    (real : ∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
      ∃ X : Finset E, P X ∧ (∑ e ∈ X, c e) ≤ (a : ℝ) * mwPotential (fun e => (w e : ℝ)) c) :
    let L := (play w N W next).cuts
    (∀ X ∈ L, P X ∧ ∀ e ∈ X, 0 < w e) ∧
    ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤ 4*(w e : ℝ)*a := by
  let r := (2*(N : ℚ≥0))⁻¹
  let δ := (N : ℚ≥0)⁻¹
  have hN : 0 < (N : ℚ≥0) := by exact_mod_cast pos
  have ha := zero_lt_one.trans_le one
  have hr : 0 < r := by unfold r; positivity
  have small : r ≤ δ := by
    refine inv_anti₀ hN ?_
    rw [two_mul]
    exact le_add_of_nonneg_right zero_le
  have horizon (e : E) : Real.log ((∑ x, ((max δ (w x) : ℚ≥0) : ℝ)) /
      ((max δ (w e) : ℚ≥0) : ℝ)) ≤ ((r*a : ℚ≥0) : ℝ) * (edgeRounds N W : ℝ) := by
    refine (edge_floor_horizon_le pos card w W mass e).trans ?_
    exact mul_le_mul_of_nonneg_right (NNRat.cast_le.mpr
      (le_mul_of_one_le_right hr.le one)) (Nat.cast_nonneg _)
  obtain ⟨valid,bound⟩ := runFloored_spec w a (r*a) δ P oracle ha (mul_pos hr ha)
    (inv_pos.mpr hN) (mul_le_mul_of_nonneg_right small ha.le) floor rational real
    (edgeRounds N W) horizon
  have eq : play w N W next = runFloored w a (r*a) δ oracle (edgeRounds N W) := by
    rw [agrees]
    exact rescale _ a r ha _ _
  dsimp only
  rw [play_length,eq]
  exact ⟨valid,fun e => (div_le_iff₀ (Nat.cast_pos.mpr (edgeRounds_pos N W))).mpr (bound e)⟩

end DirectedFlowCutGap.FactorFreeRecurrence
