import DirectedFlowCutGap.RationalFactorSensitiveHorizon
import DirectedFlowCutGap.NNRatStoredBounds

/-! Bound the canonical rational words in the floored, penalized price
vectors by the weight width, dimension, parameters and reached rounds. -/
namespace DirectedFlowCutGap.RationalClippedQueryWidths

open scoped NNRat BigOperators
open RationalWeakFamily (cost_power factorRate penalizedCosts run run_length)
open NNRatStoredBounds (Bounded add_bounded div_bounded max_bounded mono mul_bounded one_bounded
  pow_bounded sum_bounded)
open RawNonnegativeRational (Code)

private theorem natCast_bounded (n : ℕ) : Bounded (n : ℚ≥0) n.size := by
  have limit : (Code.ofNat n).Bounded n.size :=
    ⟨Nat.le_of_lt (Nat.size_le.mp le_rfl),Nat.one_le_two_pow⟩
  simpa only [Code.value_ofNat] using NNRatStoredBounds.value_bounded limit

private theorem inverse_bounded (n : ℕ) : Bounded ((n : ℚ≥0)⁻¹) n.size := by
  rw [← one_div]
  simpa only [Nat.zero_add] using div_bounded one_bounded (natCast_bounded n)

def stepWidth (N a stored : ℕ) : ℕ :=
  a.size+(2*N).size+(max stored N.size+a.size)+1

private theorem step_bounded (N a stored : ℕ) {weight : ℚ≥0} (fit : Bounded weight stored) :
    Bounded (1 + factorRate N a / (max ((N : ℚ≥0)⁻¹) weight * (a : ℚ≥0)))
      (stepWidth N a stored) := by
  have floor := mono (inverse_bounded N) (le_max_right stored N.size)
  have observed := mono fit (le_max_left stored N.size)
  have effective := max_bounded floor observed
  have factor := natCast_bounded a
  have rate : Bounded (factorRate N a) (a.size+(2*N).size) := by
    have twice : (((2*N : ℕ) : ℚ≥0)) = 2*(N : ℚ≥0) := by push_cast; rfl
    unfold factorRate
    rw [← twice]
    exact mul_bounded factor (inverse_bounded (2*N))
  simpa only [stepWidth,Nat.zero_add] using
    add_bounded one_bounded (div_bounded rate (mul_bounded effective factor))

private theorem price_bounded {E : Type} [DecidableEq E] (N a stored rounds : ℕ)
    (w : E → ℚ≥0) (fits : ∀ e, Bounded (w e) stored) (oracle : (E → ℚ≥0) → Finset E)
    (e : E) :
    Bounded ((run (fun e => max ((N : ℚ≥0)⁻¹) (w e)) a (factorRate N a) oracle rounds).costs e)
      (stepWidth N a stored*rounds) := by
  let w' := fun e => max ((N : ℚ≥0)⁻¹) (w e)
  let history := run w' a (factorRate N a) oracle rounds
  let count := history.cuts.countP (fun X => decide (e ∈ X))
  have visits : count ≤ rounds := by
    have bound := List.countP_le_length (p := fun X : Finset E => decide (e ∈ X)) (l := history.cuts)
    rw [show history.cuts.length = rounds from run_length ..] at bound
    exact bound
  change Bounded (history.costs e) _
  rw [show history.costs e = _ from cost_power w' a (factorRate N a) oracle rounds e]
  exact mono (pow_bounded (step_bounded N a stored (fits e)) count)
    (Nat.mul_le_mul_left _ visits)

def queryWidth (edges N a stored rounds : ℕ) : ℕ :=
  (edges+1)*(stepWidth N a stored*rounds+stored+1)+a.size+1

theorem queryWidth_mono {edges N a stored t T : ℕ} (rounds : t ≤ T) :
    queryWidth edges N a stored t ≤ queryWidth edges N a stored T := by
  unfold queryWidth
  gcongr

theorem query_bounded {E : Type} [Fintype E] [DecidableEq E] (N a stored rounds : ℕ)
    (w : E → ℚ≥0) (fits : ∀ e, Bounded (w e) stored) (oracle : (E → ℚ≥0) → Finset E)
    (e : E) :
    let state := run (fun e => max ((N : ℚ≥0)⁻¹) (w e)) a (factorRate N a)
      (oracle ∘ penalizedCosts w a) rounds
    Bounded (penalizedCosts w a state.costs e) (queryWidth (Fintype.card E) N a stored rounds) := by
  let state := run (fun e => max ((N : ℚ≥0)⁻¹) (w e)) a (factorRate N a)
    (oracle ∘ penalizedCosts w a) rounds
  let width := stepWidth N a stored*rounds
  have price (i : E) : Bounded (state.costs i) width :=
    price_bounded N a stored rounds w fits (oracle ∘ penalizedCosts w a) i
  have terms (i : E) : Bounded (state.costs i*w i) (width+stored) :=
    mul_bounded (price i) (fits i)
  have summed : Bounded (∑ i, state.costs i*w i) (Fintype.card E*(width+stored+1)) := by
    simpa only [Finset.card_univ] using sum_bounded Finset.univ _ _ (fun i _ => terms i)
  have penalty := add_bounded (mul_bounded (natCast_bounded a) summed) one_bounded
  change Bounded (penalizedCosts w a state.costs e) (queryWidth _ N a stored rounds)
  unfold penalizedCosts
  split
  · apply mono (price e)
    unfold queryWidth
    change width ≤ (Fintype.card E+1)*(width+stored+1)+a.size+1
    rw [Nat.add_mul,Nat.one_mul]
    omega
  · apply mono penalty
    unfold queryWidth
    change a.size+Fintype.card E*(width+stored+1)+0+1 ≤
      (Fintype.card E+1)*(width+stored+1)+a.size+1
    rw [Nat.add_mul,Nat.one_mul]
    omega

end DirectedFlowCutGap.RationalClippedQueryWidths
