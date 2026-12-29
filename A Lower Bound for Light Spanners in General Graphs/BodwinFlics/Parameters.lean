import BodwinFlics.FixedProjection
import BodwinFlics.Sizes
/-! §2.4, fixed k. Explicit integral choices of n, s = ε⁻¹ and the
last spacer. These constants may depend on k and the GC constant C. -/
namespace BodwinFlics
variable {k C t m N : ℕ}

def chordFactor (k C : ℕ) : ℕ :=
  max (2*k+1) (4*(C*(5*C^(k-1)))*8^(2*k))

def sizeFactor (k C : ℕ) : ℕ := 4*(k*chordFactor k C)*(5*C^(k-1))

theorem chordFactor_gt (k C : ℕ) : 2*k < chordFactor k C :=
  Nat.lt_of_succ_le (le_max_left _ _)

theorem sizeFactor_pos (hk : 2 ≤ k) (hC : 4 ≤ C) : 1 ≤ sizeFactor k C := by
  have hh := chordFactor_gt k C
  have hh' : 0 < chordFactor k C := by omega
  unfold sizeFactor
  exact Nat.succ_le_iff.mpr (by positivity)

theorem power_identity (hk : 2 ≤ k) (t : ℕ) :
    t*t^ (2*(k-1)) = t^(2*k-1) := by
  rw [← pow_succ', show 2*(k-1)+1 = 2*k-1 by omega]

theorem capacity_param (hk : 2 ≤ k) (hm : m ≤ 5*(C*t^2)^(k-1)) :
    4*(k*(chordFactor k C*t))*m ≤ sizeFactor k C*t^(2*k-1) := by
  apply (Nat.mul_le_mul_left _ hm).trans
  unfold sizeFactor
  rw [mul_pow, ← power_identity hk t, pow_mul]
  exact le_of_eq (by ring)

theorem cutoff_param (hk : 2 ≤ k) (hm : m ≤ 5*(C*t^2)^(k-1)) :
    4*(C*t^2*m)*8^(2*k) ≤ (2*k).factorial * (chordFactor k C*t)^(2*k) := by
  let S := chordFactor k C
  have hP : 4*(C*(5*C^(k-1)))*8^(2*k) ≤ S^(2*k) :=
    (le_max_right _ _).trans (Nat.le_self_pow (by omega : 2*k ≠ 0) S)
  calc
    _ ≤ 4*(C*t^2*(5*(C*t^2)^(k-1)))*8^(2*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm))
    _ = (4*(C*(5*C^(k-1)))*8^(2*k))*t^(2*k) := by
      rw [mul_pow (C) (t^2),pow_mul t 2 k,show (t^2)^k = t^2*(t^2)^(k-1) by
        rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ k by omega)]]
      ring
    _ ≤ S^(2*k)*t^(2*k) := Nat.mul_le_mul_right _ hP
    _ = (S*t)^(2*k) := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

theorem density_param (hk : 2 ≤ k) (hC : 4 ≤ C) (t : ℕ) :
    (t^2)^k ≤ t^2*(C*t^2)^(k-1) := by
  calc
    _ = t^2 * (t^2)^(k-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ k by omega)]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.le_mul_of_pos_left _ (by omega)) _)

theorem small_threshold {s : ℕ} (hs : 2*k < s) (hN : 4*k < N) :
    threshold k s < N := by
  have hh : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hN' : 4*(k:ℝ) < N := by exact_mod_cast hN
  unfold threshold
  nlinarith [inv_le_one_of_one_le₀ hh, Nat.cast_nonneg (α := ℝ) k]

end BodwinFlics
