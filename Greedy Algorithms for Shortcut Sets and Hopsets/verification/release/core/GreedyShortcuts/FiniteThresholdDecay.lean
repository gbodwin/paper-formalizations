import GreedyShortcuts.FiniteThresholdGreedy
import GreedyShortcuts.FiniteCubicDecay

/-! Quantitative stopping for the actual raw-potential minimizer. The clipped
sequence below is proof bookkeeping only; it does not change the algorithm. -/
namespace GreedyShortcuts.FiniteThresholdGreedy.System
variable {α : Type*} [DecidableEq α]
variable (A : FiniteThresholdGreedy.System α)

noncomputable def livePotential (n : ℕ) : ℕ := by
  classical
  exact if A.stopped (A.run n).1 then 0 else A.potential (A.run n).1

theorem livePotential_le (n : ℕ) : A.livePotential n ≤ A.potential (A.run n).1 := by
  classical
  unfold livePotential
  split_ifs <;> omega

theorem livePotential_antitone : Antitone A.livePotential := by
  classical
  apply antitone_nat_of_succ_le
  intro n
  by_cases hs : A.stopped (A.run n).1
  · have hn : A.stopped (A.run (n+1)).1 := by
      rw [run_succ,A.step_of_stopped _ hs]
      exact hs
    simp only [livePotential,ite_eq_left hs,ite_eq_left hn,Nat.le_refl]
  · have hl : A.livePotential n = A.potential (A.run n).1 := by
      simp only [livePotential,ite_eq_right hs]
    rw [hl]
    exact (A.livePotential_le (n+1)).trans (A.step_potential_le (A.run n))

/-- A relative rate for the unchanged raw greedy gives a finite stopping
time. Strict progress already ensures that nonstopped states have positive raw potential. -/
theorem stopped_after_relative_blocks (B k : ℕ) (hB : 0 < B)
    (hrate : ∀ S : A.State,¬ A.stopped S.1 →
      A.potential S.1 ≤ B*(A.potential S.1-A.potential (A.step S).1))
    (hsmall : A.potential ∅ < 2^k) : A.stopped (A.run (k*B)).1 := by
  classical
  have hstep : ∀ n,A.livePotential n ≤ B*(A.livePotential n-A.livePotential (n+1)) := by
    intro n
    by_cases hs : A.stopped (A.run n).1
    · simp only [livePotential,ite_eq_left hs,Nat.zero_le]
    · have hl : A.livePotential n=A.potential (A.run n).1 := by
        simp only [livePotential,ite_eq_right hs]
      rw [hl]
      exact (hrate (A.run n) hs).trans (Nat.mul_le_mul_left B
        (Nat.sub_le_sub_left (A.livePotential_le (n+1)) _))
  have hz := FinitePotential.zero_after_blocks A.livePotential B k hB
    A.livePotential_antitone hstep ((A.livePotential_le 0).trans_lt hsmall)
  by_contra hs
  have hp := A.step_potential_lt (A.run (k*B)) hs
  simp only [livePotential,ite_eq_right hs] at hz
  omega

theorem final_card_of_relative_blocks (B k : ℕ) (hB : 0 < B)
    (hrate : ∀ S : A.State,¬ A.stopped S.1 →
      A.potential S.1 ≤ B*(A.potential S.1-A.potential (A.step S).1))
    (hsmall : A.potential ∅ < 2^k) :
    (A.run A.candidates.card).1.card ≤ k*B :=
  A.final_card_of_stopped_at _ (A.stopped_after_relative_blocks B k hB hrate hsmall)

/-- A trace that follows the exact minimum potential at each active state
inherits the cubic stopping bound under any tie rule. -/
theorem trace_stopped_after_cubic_budget (H : ℕ → A.State)
    (hnext : ∀ i, A.potential (H (i+1)).1 ≤ A.potential (A.step (H i)).1)
    (hstable : ∀ i, A.stopped (H i).1 → A.stopped (H (i+1)).1)
    (S D C : ℕ) (hD : 0 < D) (hC : 0 < C)
    (hrate : ∀ X : A.State, ¬ A.stopped X.1 →
      let drop := A.potential X.1 - A.potential (A.step X).1
      (A.potential X.1)^3 ≤ C*S^3*drop ∧ D^3 ≤ C*drop) :
    A.stopped (H (2*(C*S/D^2+1))).1 := by
  classical
  let P := fun i => if A.stopped (H i).1 then 0 else A.potential (H i).1
  have hlive (i : ℕ) (h : ¬A.stopped (H i).1) : P i = A.potential (H i).1 := by
    simp only [P, ite_eq_right h]
  have hle (i : ℕ) : P (i+1) ≤ A.potential (A.step (H i)).1 := by
    exact (show P (i+1) ≤ A.potential (H (i+1)).1 by dsimp [P]; split_ifs <;> omega).trans (hnext i)
  have hmono : Antitone P := by
    apply antitone_nat_of_succ_le
    intro i
    by_cases hs : A.stopped (H i).1
    · simp only [P,ite_eq_left hs,ite_eq_left (hstable i hs),Nat.le_refl]
    · rw [hlive i hs]
      exact (hle i).trans (A.step_potential_le (H i))
  have hdrop (i : ℕ) (h : ¬A.stopped (H i).1) :
      A.potential (H i).1 - A.potential (A.step (H i)).1 ≤ P i - P (i+1) := by
    rw [hlive i h]
    exact Nat.sub_le_sub_left (hle i) _
  have hcube (i : ℕ) : (P i)^3 ≤ C*S^3*(P i-P (i+1)) := by
    by_cases hs : A.stopped (H i).1
    · simp [P,hs]
    · have h := (hrate (H i) hs).1.trans (Nat.mul_le_mul_left (C*S^3) (hdrop i hs))
      simpa only [hlive i hs] using h
  have hfloor (i : ℕ) (hp : 0 < P i) : D^3 ≤ C*(P i-P (i+1)) := by
    have hs : ¬A.stopped (H i).1 := fun h => by simp [P,h] at hp
    exact (hrate (H i) hs).2.trans (Nat.mul_le_mul_left C (hdrop i hs))
  have hz := FinitePotential.zero_after_cubic_active_floor P S D C hD hC hmono hcube hfloor
  by_contra hs
  rw [hlive _ hs] at hz
  have hh := A.step_potential_lt _ hs
  omega

theorem stopped_after_cubic_budget (S D C : ℕ) (hD : 0 < D) (hC : 0 < C)
    (hrate : ∀ X : A.State, ¬ A.stopped X.1 →
      let drop := A.potential X.1 - A.potential (A.step X).1
      (A.potential X.1)^3 ≤ C*S^3*drop ∧ D^3 ≤ C*drop) :
    A.stopped (A.run (2*(C*S/D^2+1))).1 := by
  apply A.trace_stopped_after_cubic_budget A.run (fun _ => le_rfl) _ S D C hD hC hrate
  intro i hi
  rwa [run_succ,A.step_of_stopped _ hi]

end GreedyShortcuts.FiniteThresholdGreedy.System
