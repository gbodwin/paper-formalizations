import Stop
import Agreement
import GreedyShortcuts.KernelSamplingBalance
namespace ShortcutRAM
theorem space (c : Config) : Room c := by
  unfold Room
  refine Nat.lt_of_le_of_lt ?_ (fits c)
  have hn : c.n^3 ≤ (c.n+c.input.size+2)^6 := calc
    _ ≤ (c.n+c.input.size+2)^3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hn2 : c.n^2 ≤ (c.n+c.input.size+2)^6 := calc
    _ ≤ (c.n+c.input.size+2)^2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hn1 := Nat.le_self_pow (by decide : 6 ≠ 0) (c.n+c.input.size+2)
  rw [Nat.mul_assoc 4 c.n c.n,Nat.mul_assoc 4 (c.n*c.n) c.n,← pow_two,← pow_succ]
  change 64+4*c.n+4*c.n^2+4*c.n^3 ≤ _
  omega
end ShortcutRAM

namespace GreedyShortcuts.KernelSamplingBalance
/-- Exact obstruction to deriving the stronger prose estimate from
the *numerical allowance*. This is not an algorithmic lower bound. -/
theorem cube_allowance (n B b : ℕ) (h : 42*logarithm n*n ≤ B*b^2) :
    (42*logarithm n)^3*n^3 ≤ B^3*(b^3)^2 := by
  have := Nat.pow_le_pow_left h 3
  rw [mul_pow (42*logarithm n) n,mul_pow B (b^2),← pow_mul] at this
  rw [← pow_mul]
  exact this

theorem parameter_gap (C n B : ℕ) (hn : 0<n) (hB : 0<B)
    (hs : C^2 < logarithm n) :
    C^2 * (logarithm n)^2 * n^3 < B^3*((parameter n B)^3)^2 := by
  refine lt_of_lt_of_le ?_ (cube_allowance _ _ _ (parameter_target _ _ hB))
  have hp : 0 < logarithm n := by unfold logarithm; omega
  apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
  calc
    _ < logarithm n * (logarithm n)^2 := Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ = (logarithm n)^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _
end GreedyShortcuts.KernelSamplingBalance
