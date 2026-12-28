import RestorableShortestPaths.AppendixCounts
import RestorableShortestPaths.Refinement27
import RestorableShortestPaths.SourceChecks

namespace CountReadback
open RestorableShortestPaths AppendixTree

-- Each child root belongs to its copy. Count only the proper prefixes
-- outside that copy. This is the inequality used in the induction.
theorem step (d : ℕ) (ds : List ℕ) :
    (nodes (d::ds)).card ≤ d * (nodes ds).card + d^2 := by
  rw [pow_two, Nat.add_comm]
  exact nodes_bound d ds

theorem corrected {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    (nodes (widths t (k+1))).card ≤ 2*(k+1)*(t^(2^k))^2 := by
  have h := widths_vertices ht (k+1)
  rw [pow_succ 2 k,pow_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

theorem fits {n t σ : ℕ} (ht : 1 ≤ t) (k : ℕ)
    (budget : 4*(k+1)*σ*(t^(2^k))^2 ≤ n) :
    2*(σ*(nodes (widths t (k+1))).card) ≤ n := by
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left σ (corrected ht k))).trans ?_
  convert budget using 1
  ring

theorem base_two : (nodes [2]).card = 5 ∧ (nodes [2]).card ≠ 2*1*2^2 := by decide

theorem branching :
    (stems 4).card = 10 ∧ (nodes [4,2]).card = 30 ∧
      (nodes [4,2]).card ≠ 4*(nodes [2]).card + 4^2 := by decide

#print axioms corrected
#print axioms step
#print axioms fits
#print axioms base_two
#print axioms branching
end CountReadback
