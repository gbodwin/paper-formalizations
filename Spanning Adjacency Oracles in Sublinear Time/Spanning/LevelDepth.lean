import Spanning.LevelRankLaw
import Spanning.LevelBudget

namespace Spanning.Levels
open Finset
variable {n k : ℕ}

theorem allocation_small (I : Input n) (m : Vertex n → ℕ)
    (hn : 2 ≤ n) (le : k+1 ≤ n) :
    n^94*allocated I k m ≤ 2^(Nat.clog 2 n*100) := by
  have sumBound : ∑ v, min (m v) (I.degree v) ≤ n*n := by
    have e := sum_le_sum (s := univ) fun v _ =>
      (min_le_right (m v) _).trans (I.degree_small v).le
    simpa [Vertex] using e
  have bound : allocated I k m ≤ n^4 := by
    have u := Nat.mul_le_mul le sumBound
    have v := Nat.mul_le_mul_right n (show k ≤ n by omega)
    have a := Nat.mul_le_mul_right (n*n) hn
    have b := Nat.mul_le_mul_right (n*(n*n)) hn
    rw [show n^4 = n*(n*(n*n)) by ring]
    unfold allocated
    omega
  calc
    _ ≤ n^94*n^4 := Nat.mul_le_mul_left _ bound
    _ = n^98 := by rw [← pow_add]
    _ ≤ n^100 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ (2^Nat.clog 2 n)^100 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _
    _ = _ := by rw [pow_mul]

theorem allocation_loss (I : Input n) (m : Vertex n → ℕ)
    (hn : 2 ≤ n) (le : k+1 ≤ n) :
    1/((n^94:ℕ):ℚ) + (allocated I k m:ℚ)/2^(Nat.clog 2 n*100) ≤ 1/((n^93:ℕ):ℚ) := by
  have a : (0:ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  push_cast
  have e : (allocated I k m:ℚ)/2^(Nat.clog 2 n*100) ≤ 1/(n:ℚ)^94 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast allocation_small I m hn le
  apply le_trans (add_le_add_right e _)
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ (n:ℚ) 93,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn : (1:ℚ)+1 ≤ n) (by positivity)

end Spanning.Levels
