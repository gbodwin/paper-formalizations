import GreedyShortcuts.ChainLatestTailHighPhase
import GreedyShortcuts.ChainRankPopulationHalving
import GreedyShortcuts.FinitePopulationDecay

/-! The original raw maximizers admit phase bounds that depend on the
live demands and comparison counts at the actual phase start. -/
namespace GreedyShortcuts.ChainDistance.Context

open DirectedPaths Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

private theorem population_payment {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {Q : ℕ} (hQ : 2 ≤ Q) (hbad : ¬ T.stopped Q H) : ∃ e ∈ candidates T.G,
    Q^3 ≤ rankPopulationFactor (Fintype.card I)*(T.potential H-T.potential (insert e H)) := by
  have hex : ∃ st ∈ T.important, Q < T.distance H st.1 st.2 := by
    by_contra! hn
    exact hbad hn
  obtain ⟨st,hst,hfar⟩ := hex
  obtain ⟨e,he,hgain⟩ := T.distance_cubed_le_population_factor_gain hH hst (by omega)
  exact ⟨e,he,(Nat.pow_le_pow_left hfar.le 3).trans hgain⟩

/-- Only demands above their endpoint floors at the phase start count
in the unshifted rank-population bound. -/
theorem trace_stopped_population_unsaturated (H : ℕ → Finset (V × V)) (Q : ℕ)
    (hQ : 2 ≤ Q) (hlegal : ∀ i, H i ⊆ candidates T.G) (hmono : Monotone H)
    (hbest : ∀ i, ¬ T.stopped Q (H i) → ∀ e ∈ candidates T.G,
      T.potential (H (i+1)) ≤ T.potential (insert e (H i))) :
    let U := (T.unsaturated (H 0)).card
    T.stopped Q (H (2*(rankPopulationDecayFactor (Fintype.card I)*U/Q^2+1))) := by
  let U := (T.unsaturated (H 0)).card
  let q := max 2 ((Fintype.card I).log2+1)
  apply T.trace_stopped_of_cubic_excess_budget H Q _ (256*U^3) 0 (Q^3)
    (rankPopulationFactor (Fintype.card I)) hQ hlegal hmono hbest
  · intro i hi M hcap
    let A := T.algorithm Q hQ
    let X : A.State := ⟨H i,hlegal i⟩
    have hx : ¬ A.stopped X.1 := hi
    have hmoment := T.step_excess_cubed Q hQ X hi
    rw [T.excess_drop_eq] at hmoment
    have hgain := hcap (A.bestEdge X hx).1 (A.bestEdge X hx).2.1
    have hstep : T.potential (H i) - T.potential (A.step X).1 ≤ M := by
      simpa only [FiniteThresholdGreedy.System.step,dite_eq_left hx,X] using hgain
    have hu := Finset.card_le_card (T.unsaturated_antitone (hmono (Nat.zero_le i)))
    simp only [Nat.sub_zero]
    exact hmoment.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hu 3)) hstep)
  · intro i hi
    exact T.population_payment (hlegal i) hQ hi
  · intro E hm hc hf
    simp only [Nat.sub_zero] at hc
    exact FinitePotential.zero_after_population_scaled_floor E U Q q
      (by omega) (by dsimp only [q]; omega) hm hc hf

/-- The rank-population floor pays the remaining shifted account. The
cubic center only uses latest covered tails and demands above two. -/
theorem trace_stopped_latest_high_population (H : ℕ → Finset (V × V)) (Q W : ℕ)
    (hQ : 2 ≤ Q) (hlegal : ∀ i, H i ⊆ candidates T.G) (hmono : Monotone H)
    (hbest : ∀ i, ¬ T.stopped Q (H i) → ∀ e ∈ candidates T.G,
      T.potential (H (i+1)) ≤ T.potential (insert e (H i)))
    (hW : 6*(T.latestTailChoices (H 0)).card*(T.aboveTwo (H 0)).card^2 ≤ W^3) :
    let q := max 2 ((Fintype.card I).log2+1)
    let reserve := (T.uncoveredUnsaturated (H 0)).card
    T.stopped Q (H (q^4*W/Q^2+1 + ((512*q^4*W*Q+512*q^6*reserve)/Q^3+1))) := by
  let q := max 2 ((Fintype.card I).log2+1)
  let reserve := (T.uncoveredUnsaturated (H 0)).card
  apply T.trace_stopped_of_cubic_excess_budget H Q _ (W^3) reserve (Q^3)
    (rankPopulationFactor (Fintype.card I)) hQ hlegal hmono hbest
  · intro i _ M hcap
    exact (T.latestTail_initial_reserve_moment (hmono (Nat.zero_le i)) (hlegal i) M hcap).trans
      (Nat.mul_le_mul_right M hW)
  · intro i hi
    exact T.population_payment (hlegal i) hQ hi
  · intro E hm hc hf
    exact FinitePotential.zero_after_shifted_population_floor E W reserve Q q (by omega) hm hc hf

/-- Apply the demand-sensitive bound to a phase starting at any round
of the original run, with a target at or above its cutoff. -/
theorem run_phase_stopped_population_unsaturated (D : ℕ) (hD : 2 ≤ D)
    (Q start : ℕ) (hcut : D ≤ Q) :
    let A := T.algorithm D hD
    let U := (T.unsaturated (A.run start).1).card
    T.stopped Q (A.run (start+2*(rankPopulationDecayFactor (Fintype.card I)*U/Q^2+1))).1 := by
  let A := T.algorithm D hD
  let H := fun i => (A.run (start+i)).1
  obtain ⟨hm,hb⟩ := T.run_segment_maximizes D Q start hD hcut
  simpa only [H,Nat.add_zero,A] using
    T.trace_stopped_population_unsaturated H Q (hD.trans hcut) (fun i => (A.run (start+i)).2) hm hb

/-- A cube-root choice always supplies the required moment bound, even
when the initial high-demand set or comparison set is empty. -/
theorem run_phase_stopped_latest_high_population (D : ℕ) (hD : 2 ≤ D)
    (Q start : ℕ) (hcut : D ≤ Q) :
    let A := T.algorithm D hD
    let q := max 2 ((Fintype.card I).log2+1)
    let K := (T.latestTailChoices (A.run start).1).card
    let U := (T.aboveTwo (A.run start).1).card
    let W := Nat.nthRoot 3 (6*K*U^2)+1
    let reserve := (T.uncoveredUnsaturated (A.run start).1).card
    T.stopped Q (A.run (start+(q^4*W/Q^2+1 + ((512*q^4*W*Q+512*q^6*reserve)/Q^3+1)))).1 := by
  let A := T.algorithm D hD
  let H := fun i => (A.run (start+i)).1
  let value := 6*(T.latestTailChoices (H 0)).card*(T.aboveTwo (H 0)).card^2
  let W := Nat.nthRoot 3 value+1
  obtain ⟨hm,hb⟩ := T.run_segment_maximizes D Q start hD hcut
  have hW : value ≤ W^3 := (Nat.lt_pow_nthRoot_add_one (by decide) _).le
  simpa only [H,Nat.add_zero,A,W,value] using
    T.trace_stopped_latest_high_population H Q W (hD.trans hcut)
      (fun i => (A.run (start+i)).2) hm hb hW

end GreedyShortcuts.ChainDistance.Context
