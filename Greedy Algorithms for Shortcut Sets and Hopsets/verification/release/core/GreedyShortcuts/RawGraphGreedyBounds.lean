import GreedyShortcuts.RawGraphGreedy
import GreedyShortcuts.DAGBalance
import GreedyShortcuts.WarmupBound

/-! The combinatorial progress arguments apply at every legal active state
of the executable run. The balancing arithmetic is shared with the
mathematical formulation. -/
namespace GreedyShortcuts.RawGraphGreedy

variable {n : ℕ}

theorem output_card_warmup (edge : Fin n → Fin n → Bool) (β : ℕ) (hβ : 1 ≤ β) :
    (output edge β).card ≤ (Nat.log 2 (n^3)+1) * (16*n^2/β^2+1) := by
  apply WarmupBound.card_bound_of_blocks n β _ hβ (output_card_le edge β hβ)
  intro hb
  apply output_card_of_relative_progress edge β hβ (WarmupUnweighted.blockLength n β) _
  · exact Nat.zero_lt_succ _
  · simpa only [Fintype.card_fin] using WarmupUnweighted.relative_progress (Graph edge) β hb
  · exact Nat.lt_pow_succ_log_self (by decide) _

theorem output_card_dag_blocks (edge : Fin n → Fin n → Bool)
    (hG : CanonicalSegments.Acyclic (Graph edge)) (β σ : ℕ) (hβ : 8 ≤ β) (hσ : 8 ≤ σ) :
    (output edge β).card ≤ (Nat.log 2 (n^3)+1) * DAGProgress.blockLength n β σ := by
  have hD : 0 < DAGProgress.blockLength n β σ :=
    lt_of_lt_of_le (Nat.zero_lt_succ _) (le_max_left _ _)
  apply output_card_of_relative_progress edge β (by omega) _ _ hD
  · simpa only [Fintype.card_fin] using DAGProgress.relative_progress hG β σ hβ hσ
  · exact Nat.lt_pow_succ_log_self (by decide) _

/-- Explicit DAG size bound for the literal output, for every positive target. -/
theorem output_card_dag (edge : Fin n → Fin n → Bool) (hG : CanonicalSegments.Acyclic (Graph edge))
    (β : ℕ) (hβ : 1 ≤ β) (hn : 2 ≤ n) :
    ((output edge β).card : ℝ) ≤ 4*Real.logb 2 (n:ℝ) *
      (16385*(n:ℝ)^(3/(2:ℝ))/(β:ℝ)^(3/(2:ℝ)) + 147456*(n:ℝ)^2/(β:ℝ)^3) := by
  by_cases hb : β ≤ n
  · have hsqrt := DAGBalance.card_bound_of_blocks n β _ hβ (by omega) (output_card_le edge β hβ)
      (fun h => output_card_dag_blocks edge hG β _ h (DAGBalance.parameter_ge n β))
    exact (DAGBalance.card_power_bound n β _ hβ hb hsqrt).trans
      (mul_le_mul_of_nonneg_right (DAGBalance.log_cube_bound n hn) (by positivity))
  · rw [output_empty_of_le_target edge β hβ (by omega)]
    have hl : 0 ≤ Real.logb 2 (n:ℝ) :=
      (Nat.cast_nonneg (Nat.log 2 n)).trans (Real.natLog_le_logb _ _)
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

end GreedyShortcuts.RawGraphGreedy
