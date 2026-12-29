import VFTEmulators.GridPower
namespace VFTEmulators.Stream
open Finset Live Length
noncomputable section
variable {n k d Q m t D : ℕ}

def depth (n k : ℕ) := n*(k+1)+1
def bits (n k : ℕ) := 6*depth n k + 12*n
def cells (n k : ℕ) := 2^bits n k
def dust (n k : ℕ) := (3:ℚ)^depth n k / cells n k

theorem depth_ok (i : Fin k) (le : m ≤ n^(i.val+2)) : m < 2^depth n k := by
  have b : n ≤ 2^n := Nat.lt_two_pow_self.le
  have c := (Nat.pow_le_pow_left b (i.val+2)).trans
    (Nat.pow_le_pow_right (show 0 < 2^n by positivity) (show i.val+2 ≤ k+1 by omega))
  rw [depth,pow_succ,pow_mul]
  have : 0 < (2^n)^(k+1) := by positivity
  exact (le.trans c).trans_lt (by omega)

theorem grid_le (hd : 0 < D) (hq : 0 < Q) (size : m < 2^t) : grid D Q t m ≤ Q := by
  have l := (grid_error hd hq t m size).1.trans (prob_range hd m).2
  rw [div_le_iff₀ (by positivity),one_mul] at l
  exact_mod_cast l

def binary (n d k : ℕ) : Rule k (cells n k) :=
  fun i m x => decide (x.val < grid (d^i.val) (cells n k) (depth n k) m)

theorem binary_close (n k : ℕ) (hd : 0 < d) : Approx n d (binary n d k) (dust n k) := by
  intro i m le
  have hp := pow_pos hd i.val
  have hq : 0 < cells n k := by unfold cells;positivity
  have lim := depth_ok i le
  simp only [binary,decide_eq_true_eq,avg_cut (grid_le hp hq lim)]
  obtain ⟨lo,hi⟩ := grid_error hp hq _ _ lim
  exact ⟨sub_nonneg.mpr lo,hi⟩

theorem capacity (hk : k ≤ n) :
    groups n k * (n+1)^7 * (3^depth n k * (2^depth n k)^4) ≤ cells n k := by
  have a : groups n k ≤ (2^n)^5 := by
    have h : n ≤ 2^n := Nat.lt_two_pow_self.le
    unfold groups
    exact (Nat.mul_le_mul (Nat.mul_le_mul h h)
      (Nat.mul_le_mul (Nat.mul_le_mul h h) (hk.trans h))).trans_eq (by ring)
  have b : (n+1)^7 ≤ (2^n)^7 := Nat.pow_le_pow_left Nat.lt_two_pow_self _
  have c : 3^depth n k ≤ (2^2)^depth n k := Nat.pow_le_pow_left (by decide) _
  apply (Nat.mul_le_mul (Nat.mul_le_mul a b) (Nat.mul_le_mul_right _ c)).trans_eq
  unfold cells bits
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  congr 1;ring

theorem tiny (hk : k ≤ n) :
    (groups n k : ℚ)*dust n k ≤ 1 / ((n:ℚ)+1)^7 := by
  have a := (Nat.mul_le_mul_left (groups n k * (n+1)^7)
    (Nat.le_mul_of_pos_right (3^depth n k) (show 0 < (2^depth n k)^4 by positivity))).trans
      (capacity hk)
  have hq : 0 < cells n k := by unfold cells;positivity
  unfold dust
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [mul_right_comm]
  exact_mod_cast a
end
end VFTEmulators.Stream
