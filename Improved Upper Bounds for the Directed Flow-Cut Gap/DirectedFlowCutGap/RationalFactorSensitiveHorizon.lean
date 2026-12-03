import DirectedFlowCutGap.RationalScaledEdgeHorizon

/-! Use the rounding factor in the learning rate and in the number of
rounds. The floor on positive weights stays unchanged. -/
namespace DirectedFlowCutGap.RationalWeakFamily

open scoped BigOperators NNRat

def factorRounds (N : Nat) (W : ℚ≥0) (a : Nat) : Nat :=
  2*⌈(N : ℚ≥0)/(a : ℚ≥0)⌉₊*(⌈edgeMagnitude N W⌉₊).size+1

private theorem factorRounds_pos (N : Nat) (W : ℚ≥0) (a : Nat) : 0 < factorRounds N W a := by
  unfold factorRounds
  omega

private theorem recurrence_rounds_le {N a : Nat} (positive : 0 < a) (W : ℚ≥0) :
    edgeRounds N W ≤ a*factorRounds N W a := by
  let depth := (⌈edgeMagnitude N W⌉₊).size
  let quotient := ⌈(N : ℚ≥0)/(a : ℚ≥0)⌉₊
  have aPos : 0 < (a : ℚ≥0) := by exact_mod_cast positive
  have reached : N ≤ quotient*a := by
    have raw := (div_le_iff₀ aPos).mp (Nat.le_ceil ((N : ℚ≥0)/(a : ℚ≥0)))
    exact_mod_cast raw
  change 2*N*depth+1 ≤ a*(2*quotient*depth+1)
  calc
    _ = (2*depth)*N+1 := by ring
    _ ≤ (2*depth)*(quotient*a)+a := Nat.add_le_add (Nat.mul_le_mul_left (2*depth) reached) positive
    _ = _ := by ring

/-- Bounding the floor-to-factor ratio bounds the actual output horizon. -/
theorem factorRounds_le_of_floorScale {N a limit : Nat} (positive : 0 < a)
    (fits : N ≤ limit*a) (W : ℚ≥0) : factorRounds N W a ≤ 2*limit*(⌈edgeMagnitude N W⌉₊).size+1 := by
  have aPos : 0 < (a : ℚ≥0) := by exact_mod_cast positive
  have quotient : ⌈(N : ℚ≥0)/(a : ℚ≥0)⌉₊ ≤ limit := by
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ aPos).mpr (by exact_mod_cast fits)
  unfold factorRounds
  gcongr

def factorRate (N a : Nat) : ℚ≥0 := (a : ℚ≥0) * (2*(N : ℚ≥0))⁻¹

private theorem scaled_floor_horizon {E : Type} [Fintype E] {N a : Nat}
    (floored : 0 < N) (positive : 0 < a) (card : Fintype.card E ≤ N*N)
    (w : E → ℚ≥0) (W : ℚ≥0) (mass : (∑ e,w e) ≤ 2*W) (e : E) :
    Real.log ((∑ x, ((max ((N : ℚ≥0)⁻¹) (w x) : ℚ≥0) : ℝ)) /
      ((max ((N : ℚ≥0)⁻¹) (w e) : ℚ≥0) : ℝ)) ≤
        (factorRate N a : ℝ)*(factorRounds N W a : ℝ) := by
  have fst := edge_floor_horizon_le floored card w W mass e
  have ordered : (edgeRounds N W : ℝ) ≤ (a : ℝ)*(factorRounds N W a : ℝ) := by
    exact_mod_cast recurrence_rounds_le positive W
  let oldRate : ℝ := (((2*(N : ℚ≥0))⁻¹ : ℚ≥0) : ℝ)
  have nonnegative : 0 ≤ oldRate := NNRat.cast_nonneg _
  refine fst.trans ((mul_le_mul_of_nonneg_left ordered nonnegative).trans_eq ?_)
  simp only [oldRate,factorRate,NNRat.cast_mul,NNRat.cast_natCast]
  ring

def runEdgeWithFactor {E : Type} [Fintype E] [DecidableEq E] (N : Nat) (W : ℚ≥0) (a : Nat)
    (w : E → ℚ≥0) (oracle : (E → ℚ≥0) → Finset E) : History E :=
  runFloored w a (factorRate N a) ((N : ℚ≥0)⁻¹) oracle (factorRounds N W a)

theorem runEdgeWithFactor_length {E : Type} [Fintype E] [DecidableEq E] (N : Nat) (W : ℚ≥0)
    (a : Nat) (w : E → ℚ≥0) (oracle : (E → ℚ≥0) → Finset E) :
    (runEdgeWithFactor N W a w oracle).cuts.length = factorRounds N W a := run_length ..

theorem runEdgeWithFactor_spec {E : Type} [Fintype E] [DecidableEq E] {N a : Nat}
    (floored : 0 < N) (positive : 0 < a) (card : Fintype.card E ≤ N*N)
    (W : ℚ≥0) (w : E → ℚ≥0) (P : Finset E → Prop) (oracle : (E → ℚ≥0) → Finset E)
    (mass : (∑ e,w e) ≤ 2*W) (floor : ∀ e, 0 < w e → (N : ℚ≥0)⁻¹ ≤ w e)
    (cost : ∀ c : E → ℚ≥0, P (oracle c) ∧ (∑ e ∈ oracle c,c e) ≤ (a : ℚ≥0)*∑ e,c e*w e)
    (realCost : ∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
      ∃ X : Finset E, P X ∧ (∑ e ∈ X,c e) ≤ (a : ℝ)*mwPotential (fun e => (w e : ℝ)) c) :
    let result := runEdgeWithFactor N W a w oracle
    (∀ X ∈ result.cuts, P X ∧ ∀ e ∈ X, 0 < w e) ∧
      ∀ e, (result.cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (factorRounds N W a : ℝ) ≤ 4*(w e : ℝ)*a := by
  have dimPos : 0 < (N : ℚ≥0) := by exact_mod_cast floored
  have aPos : 0 < (a : ℚ≥0) := by exact_mod_cast positive
  have ratePos : 0 < factorRate N a := by unfold factorRate; positivity
  have rateBound : factorRate N a ≤ (N : ℚ≥0)⁻¹*(a : ℚ≥0) := by
    have double : (N : ℚ≥0) ≤ 2*(N : ℚ≥0) := by
      rw [two_mul]
      exact le_add_of_nonneg_right zero_le
    rw [factorRate,mul_comm ((N : ℚ≥0)⁻¹)]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ dimPos double) zero_le
  obtain ⟨valid,counts⟩ := runFloored_spec w (a : ℚ≥0) (factorRate N a) ((N : ℚ≥0)⁻¹)
    P oracle aPos ratePos (inv_pos.mpr dimPos) rateBound floor cost
    (fun c h => by simpa only [NNRat.cast_natCast] using realCost c h) _ (scaled_floor_horizon floored positive card w W mass)
  refine ⟨valid,fun e => (div_le_iff₀ (Nat.cast_pos.mpr (factorRounds_pos N W a))).mpr ?_⟩
  simpa only [runEdgeWithFactor,NNRat.cast_natCast] using counts e

end DirectedFlowCutGap.RationalWeakFamily
