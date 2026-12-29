import VFTEmulators.CheckpointTwentyFour

namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 800000

def coeff (four : Bool) : ℕ := if four then 12 else 6
def raw (four : Bool) (n d : ℕ) := (coeff four:ℝ)*d*Real.log n/n
def chance (four : Bool) (n d : ℕ) := min 1 (raw four n d)
def scaleOK (four : Bool) (n f d : ℕ) : Prop :=
  if four then n*f ≤ d^3 ∧ 2*f ≤ d else n*f ≤ d^2
def exponent (f : ℕ) := max (3*f) (f+3)

variable {n d f : ℕ} {four : Bool}
theorem logHalf (hn : 2 ≤ n) : (1:ℝ)/2 ≤ Real.log n := by
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0:ℝ) < 2))
  rw [Real.log_inv] at a
  exact le_trans (by norm_num at a;linarith : (1:ℝ)/2 ≤ Real.log 2)
    (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

theorem rawPos (four : Bool) (d : ℕ) (hn : 2 ≤ n) : 0 ≤ raw four n d := by
  have : 0 ≤ Real.log n := by linarith [logHalf hn]
  unfold raw;positivity

theorem nonfull (hn : 2 ≤ n) (hf : 1 ≤ f) (h : scaleOK four n f d)
    (l : raw four n d < 1) : 2*f ≤ d ∧ 3 ≤ d := by
  unfold raw at l
  rw [div_lt_iff₀ (by positivity),one_mul] at l
  have a : 3*d < n := by
    have c : (6:ℝ) ≤ coeff four := by cases four <;> norm_num [coeff]
    have w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) d))
      (show 0 ≤ Real.log n by linarith [logHalf hn])
    have b : (3:ℝ)*d < n := by
      linarith only [l,w,mul_le_mul_of_nonneg_right (logHalf hn) (Nat.cast_nonneg (α:=ℝ) d)]
    exact_mod_cast b
  cases four
  · simp only [scaleOK,Bool.false_eq_true,ite_false] at h
    have w : 3*f < d := by
      by_contra! k
      nlinarith only [Nat.mul_lt_mul_of_pos_right a hf,h,Nat.mul_le_mul_left d k]
    omega
  simp only [scaleOK,ite_true] at h
  refine ⟨h.2,?_⟩
  by_contra! e
  have eq : d = 2 := by omega
  subst d
  have m : n ≤ 8 := by nlinarith only [h.1,Nat.mul_le_mul_left n hf]
  norm_num [coeff] at l
  have b : (n:ℝ) ≤ 8 := by exact_mod_cast m
  linarith [logHalf hn]

theorem countRate (hf : 1 ≤ f) (h : scaleOK four n f d)
    (large : 2*f ≤ d) (three : 3 ≤ d) {a b : ℕ} (ha : d ≤ a+f) (hb : d ≤ b+f) :
    exponent f * n ≤ coeff four * d * (if four then a*b else a) := by
  by_cases one : f = 1
  · subst f
    cases four <;> norm_num [scaleOK,coeff,exponent] at *
    · nlinarith only [h,Nat.mul_le_mul_left d (show 2*d ≤ 3*a by omega)]
    have m := Nat.mul_le_mul (show 2*d ≤ 3*a by omega) (show 2*d ≤ 3*b by omega)
    nlinarith only [h.1,Nat.mul_le_mul_left d m,Nat.zero_le (d*a*b)]
  rw [exponent,max_eq_left (by omega)]
  cases four <;> norm_num [scaleOK,coeff] at *
  · nlinarith only [h,Nat.mul_le_mul_left d (show d ≤ 2*a by omega)]
  have m := Nat.mul_le_mul (show d ≤ 2*a by omega) (show d ≤ 2*b by omega)
  nlinarith only [h.1,Nat.mul_le_mul_left d m]

end
end VFTEmulators.Bern
