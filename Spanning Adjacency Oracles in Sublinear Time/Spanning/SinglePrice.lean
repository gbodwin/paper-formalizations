import Spanning.SingleWord

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R : ℕ}

theorem size_limit (h : Limits n L R) : depth (128*L)+1 ≤ 5162*L := by
  have lp := h.basic.1
  unfold depth budget
  omega

theorem work_limit (h : Limits n L R) : work L (128*L) ≤ 19000000*L^3 := by
  have lp := h.basic.1
  have l2 : L ≤ L*L := Nat.le_mul_of_pos_left L lp
  have r : rate L ≤ 321*(L*L) := by unfold rate reserve;omega
  have p : price (128*L) (L+L) ≤ 3232*(L*L) := by
    unfold price
    calc
      _ ≤ 32*(L*L) + (128*L)*(25*L) :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have d := size_limit h
  unfold work
  calc
    _ ≤ 321*(L*L)*(5162*L)+(5162*L*(3232*(L*L))+1) := by
      exact Nat.add_le_add (Nat.mul_le_mul r (by omega))
        (Nat.add_le_add_right (Nat.mul_le_mul (by omega) p) _)
    _ = 18340586*L^3+1 := by ring
    _ ≤ _ := by
      have t : 0 < L^3 := by positivity
      omega

theorem slack (h : Limits n L R) :
    ((depth (128*L) : ℚ)+1)/2^(128*L) ≤ 1/(n:ℚ)^100 := by
  have nn := h.nLarge
  have np : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have q : (depth (128*L)+1) * n^100 ≤ 2^(128*L) := by
    have d : 5162 ≤ 2^(27*L) := by
      apply le_trans (b := 2^13) (by decide)
      have lp := h.basic.1
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have t := h.basic.2.2.1
    calc
      _ ≤ 2^(27*L)*2^L*(2^L)^100 := Nat.mul_le_mul
        ((size_limit h).trans (Nat.mul_le_mul d (h.basic.2.1.trans t)))
        (Nat.pow_le_pow_left t _)
      _ = _ := by rw [← pow_add,← pow_mul,← pow_add];congr 1;omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast q

end Spanning.Memory.Single
