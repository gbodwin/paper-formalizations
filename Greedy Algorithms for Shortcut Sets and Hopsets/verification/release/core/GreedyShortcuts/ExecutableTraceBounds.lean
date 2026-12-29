import GreedyShortcuts.FiniteExecutableGreedy
import GreedyShortcuts.FiniteGreedy
import GreedyShortcuts.FiniteThresholdDecay

/-! Tie-independent trace facts for the actual executable state sequence.
Only one-step potential values, not states or histories, are identified. -/

def GreedyShortcuts.FiniteGreedy.System.toThreshold {α : Type*} [DecidableEq α]
    (A : FiniteGreedy.System α) (hmono : Antitone A.potential) : FiniteThresholdGreedy.System α where
  candidates := A.candidates
  potential := A.potential
  stopped H := A.potential H = 0
  stopped_mono := by
    intro H J hHJ hz
    exact Nat.eq_zero_of_le_zero ((hmono hHJ).trans_eq hz)
  progress H hH hs := A.progress H hH (Nat.pos_of_ne_zero hs)

namespace GreedyShortcuts.FiniteExecutableGreedy.Represents
variable {α : Type*} [DecidableEq α] {A : FiniteThresholdGreedy.System α}
  {choices : List α} {score : Finset α → ℕ} {stopped : Finset α → Bool}
  (R : Represents A choices score stopped)
include R

theorem step_potential_eq (S : A.State) :
    A.potential (step choices score stopped S.1)=A.potential (A.step S).1 := by
  by_cases hs : A.stopped S.1
  · rw [R.step_of_stopped _ S.2 hs,A.step_of_stopped S hs]
  · obtain ⟨e,he,hstep,hm⟩ := R.step_minimizes S.1 S.2 hs
    rw [hstep]
    have hc : (A.step S).1=insert (A.bestEdge S hs).1 S.1 := by
      simp only [FiniteThresholdGreedy.System.step,dite_eq_left hs]
    rw [hc]
    exact Nat.le_antisymm (hm _ (A.bestEdge S hs).2.1) ((A.bestEdge S hs).2.2 e he)

theorem run_stable (k : ℕ) (hs : A.stopped (run choices score stopped k)) (j : ℕ) :
    run choices score stopped (k+j)=run choices score stopped k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,run,ih,R.step_of_stopped _ (R.run_legal k) hs]

theorem run_card_le (k : ℕ) : (run choices score stopped k).card≤k := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    by_cases hs : A.stopped (run choices score stopped k)
    · rw [run,R.step_of_stopped _ (R.run_legal k) hs]
      omega
    · rw [run,R.step_card_active _ (R.run_legal k) hs]
      omega

theorem final_card_of_stopped_at (k : ℕ) (hs : A.stopped (run choices score stopped k)) :
    (run choices score stopped choices.toFinset.card).card≤k := by
  by_cases hk : choices.toFinset.card≤k
  · exact (R.run_card_le _).trans hk
  · have he : choices.toFinset.card=k+(choices.toFinset.card-k) := by omega
    rw [he,R.run_stable k hs]
    exact R.run_card_le k

theorem final_card_of_cubic_budget (S D C : ℕ) (hD : 0 < D) (hC : 0 < C)
    (hrate : ∀ X : A.State, ¬ A.stopped X.1 →
      let drop := A.potential X.1 - A.potential (A.step X).1
      (A.potential X.1)^3 ≤ C*S^3*drop ∧ D^3 ≤ C*drop) :
    (run choices score stopped choices.toFinset.card).card ≤ 2*(C*S/D^2+1) := by
  let H (i : ℕ) : A.State := ⟨run choices score stopped i,R.run_legal i⟩
  apply R.final_card_of_stopped_at
  apply A.trace_stopped_after_cubic_budget H _ _ S D C hD hC hrate
  · intro i
    exact (R.step_potential_eq (H i)).le
  · intro i hi
    change A.stopped (step choices score stopped (H i).1)
    rwa [R.step_of_stopped _ (H i).2 hi]

/-- A relative decrease witnessed at every active state gives the same
stopping bound for any exact executable selector. -/
theorem final_card_of_relative_progress (D k : ℕ) (hD : 0 < D)
    (hzero : ∀ S : A.State, A.stopped S.1 ↔ A.potential S.1 = 0)
    (hrate : ∀ S : A.State, ¬A.stopped S.1 → ∃ e ∈ A.candidates,
      A.potential S.1 ≤ D*(A.potential S.1 - A.potential (insert e S.1)))
    (hsmall : A.potential ∅ < 2^k) : (run choices score stopped choices.toFinset.card).card ≤ k*D := by
  let H := run choices score stopped
  have hmono : Antitone (fun i => A.potential (H i)) := by
    apply antitone_nat_of_succ_le
    intro i
    let S : A.State := ⟨H i,R.run_legal i⟩
    exact (R.step_potential_eq S).le.trans (A.step_potential_le S)
  have hstep : ∀ i, A.potential (H i) ≤ D*(A.potential (H i)-A.potential (H (i+1))) := by
    intro i
    let S : A.State := ⟨H i,R.run_legal i⟩
    by_cases hs : A.stopped S.1
    · have hz := (hzero S).mp hs
      change A.potential (H i) = 0 at hz
      rw [hz]
      exact Nat.zero_le _
    · obtain ⟨e,he,step_eq,hm⟩ := R.step_minimizes S.1 S.2 hs
      obtain ⟨f,hf,hh⟩ := hrate S hs
      change H (i+1) = insert e (H i) at step_eq
      rw [step_eq]
      exact hh.trans (Nat.mul_le_mul_left D (Nat.sub_le_sub_left (hm f hf) _))
  have hz := FinitePotential.zero_after_blocks (fun i => A.potential (H i)) D k hD hmono hstep hsmall
  exact R.final_card_of_stopped_at _ ((hzero ⟨H (k*D),R.run_legal _⟩).mpr hz)

end GreedyShortcuts.FiniteExecutableGreedy.Represents
