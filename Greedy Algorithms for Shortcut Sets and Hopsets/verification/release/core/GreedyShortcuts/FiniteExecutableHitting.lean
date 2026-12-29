import GreedyShortcuts.ExecutableTraceBounds
import GreedyShortcuts.FiniteHitting

/-! A first-maximizer implementation of the finite greedy hitting set. -/
namespace GreedyShortcuts.FiniteExecutableHitting

open FiniteExecutableGreedy Finset

variable {n : ℕ} {D : Type*} [DecidableEq D]

def score (Q : Finset D) (F : D → Finset (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ∑ d ∈ Q, if F d ∩ S = ∅ then 1 else 0

omit [DecidableEq D] in
theorem score_eq (Q : Finset D) (F : D → Finset (Fin n)) (S : Finset (Fin n)) :
    score Q F S = FiniteHitting.potential Q F S := by
  unfold score FiniteHitting.potential FiniteHitting.missed
  simp only [Finset.disjoint_iff_inter_eq_empty]

def output (Q : Finset D) (F : D → Finset (Fin n)) : Finset (Fin n) :=
  let choices := List.finRange n
  runUntil choices (score Q F) (fun S => decide (score Q F S = 0)) choices.toFinset.card ∅

private noncomputable def system (Q : Finset D) (F : D → Finset (Fin n)) (r : ℕ)
    (hr : 0 < r) (hF : ∀ d ∈ Q, r ≤ (F d).card) : FiniteThresholdGreedy.System (Fin n) :=
  (FiniteHitting.system Q F r hr hF).toThreshold fun _ _ hST =>
    Finset.sum_le_sum fun d _ => FiniteHitting.missed_mono F d hST

private theorem represents (Q : Finset D) (F : D → Finset (Fin n)) (r : ℕ)
    (hr : 0 < r) (hF : ∀ d ∈ Q, r ≤ (F d).card) :
    Represents (system Q F r hr hF) (List.finRange n) (score Q F)
      (fun S => decide (score Q F S = 0)) where
  choices_iff v := by
    change v ∈ List.finRange n ↔ v ∈ (univ : Finset (Fin n))
    simp
  score_eq S _ := score_eq Q F S
  stopped_iff S _ := by
    change (decide (score Q F S = 0) = true) ↔ FiniteHitting.potential Q F S = 0
    simp [score_eq]

theorem output_spec (Q : Finset D) (F : D → Finset (Fin n)) (r : ℕ)
    (hr : 0 < r) (hF : ∀ d ∈ Q, r ≤ (F d).card) :
    (∀ d ∈ Q, ∃ v ∈ F d, v ∈ output Q F) ∧
    (output Q F).card ≤ (Nat.log 2 Q.card+1)*(n/r+1) := by
  unfold output
  rw [runUntil_eq_run]
  let R := represents Q F r hr hF
  refine ⟨?_,?_⟩
  · intro d hd
    have hz := R.run_terminates
    change FiniteHitting.potential Q F _ = 0 at hz
    have hm := (Finset.sum_eq_zero_iff.mp hz) d hd
    apply Finset.not_disjoint_iff.mp
    intro hh
    simp only [FiniteHitting.missed, ite_eq_left hh] at hm
    omega
  · apply R.final_card_of_relative_progress (n/r+1) (Nat.log 2 Q.card+1)
      (Nat.zero_lt_succ _) (fun _ => Iff.rfl)
    · intro S hS
      have hp : 0 < FiniteHitting.potential Q F S.1 := Nat.pos_of_ne_zero hS
      obtain ⟨v,hv⟩ := FiniteHitting.averaged_progress Q F r hr hF S.1 hp
      rw [Fintype.card_fin] at hv
      exact ⟨v,mem_univ _,FiniteCharging.relative_progress _ _ _ _ hr hv⟩
    · change FiniteHitting.potential Q F ∅ < _
      simpa [FiniteHitting.potential, FiniteHitting.missed] using Nat.lt_pow_succ_log_self (by decide) Q.card

end GreedyShortcuts.FiniteExecutableHitting
