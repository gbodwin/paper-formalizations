import Spanning.BitMean

namespace Spanning.Random
open Finset

/-- Decisions can depend on all earlier draws. Branches outside the
range of the relevant integer primitive are never visited. -/
inductive Program (A : Type) where
| stop (x : A)
| ask (m : ℕ) (pos : 0 < m) (next : ℕ → Program A)

namespace Program
variable {A : Type}

def ideal (loss : A → ℚ) : Program A → ℚ
| stop x => loss x
| ask m _ next => mean m (fun i => ideal loss (next i))

def compiled (loss : A → ℚ) (j : ℕ) : Program A → ℚ
| stop x => loss x
| ask m _ next => fairMean m j (fun i => compiled loss j (next i))

def budget (width : ℕ) : Program A → ℕ → Prop
| stop _, _ => True
| ask _ _ _, 0 => False
| ask m _ next, d+1 => m ≤ 2^width ∧ ∀ i < m, budget width (next i) d

theorem positive {loss : A → ℚ} (ok : ∀ x, 0 ≤ loss x) (j : ℕ) (p : Program A) :
    0 ≤ compiled loss j p := by
  induction p with
  | stop x => exact ok x
  | ask m h next ih =>
    rw [compiled,fairMean]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro w _
    unfold score
    split
    · exact zero_le_one
    · exact ih _

theorem compare {loss : A → ℚ} (ok : ∀ x, 0 ≤ loss x) (j : ℕ)
    {width d : ℕ} {p : Program A} (b : budget width p d) :
    compiled loss j p ≤ ideal loss p+(d:ℚ)/2^j := by
  induction p generalizing d with
  | stop x =>
    rw [compiled,ideal]
    exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
  | ask m h next ih =>
    cases d with
    | zero => exact False.elim b
    | succ d =>
      rw [budget] at b
      rw [compiled,ideal]
      have a := mean_error h j (fun i => compiled loss j (next i))
        (fun i _ => positive ok j (next i))
      apply a.trans
      have c := mean_shift h (fun i hi => ih i (b.2 i hi))
      exact (add_le_add_left c (1/2^j)).trans (le_of_eq (by push_cast; ring))

end Program
end Spanning.Random
