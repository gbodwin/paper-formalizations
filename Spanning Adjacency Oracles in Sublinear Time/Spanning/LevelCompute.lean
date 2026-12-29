import Spanning.LevelTestPower
import Spanning.LevelRatio

namespace Spanning.Levels
open Limb
variable {n k j : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {r : K}

def computeThreshold (n k j : ℕ) :=
  bisect (fun i => (powerTest n k j i).val) (productCost (k+1)) (j+1) 0

def preparation (n k j : ℕ) :=
  1+(j+1)*(productCost (k+1)+8) + 18*n+12*(j+1)

theorem compute_threshold (wide : n ≤ 2^j) (h : 1 ≤ r) (e : r^(k+1) = n) :
    let q := computeThreshold n k j
    q.val = threshold (selection h) j ∧
      q.steps+18*n+12*(j+1) = preparation n k j ∧
      ∀ i, (powerTest n k j i).steps ≤ productCost (k+1) := by
  have a : threshold (selection h) j ≤ 2^j := by
    unfold threshold
    apply Nat.floor_le_of_le
    simpa using mul_le_mul_of_nonneg_left (selection h).small
      (Nat.cast_nonneg (α := K) (2^j))
  have b : threshold (selection h) j < 0+2^(j+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos j
    omega
  obtain ⟨val,time⟩ := bisect_ok (test := fun i => (powerTest n k j i).val)
    (productCost (k+1)) (fun i => (power_test wide h e i).1) (j+1) 0 (Nat.zero_le _) b
  refine ⟨val,?_,fun i => (power_test wide h e i).2⟩
  simp only [computeThreshold,time,preparation]

theorem bit_width (n : ℕ) : n ≤ 2^(Nat.clog 2 n*100) :=
  (Nat.le_pow_clog (by decide : 1 < 2) n).trans (Nat.pow_le_pow_right (by decide) (by omega))

end Spanning.Levels
