import Spanning.OutRepeated
import Spanning.LevelRankLaw
import Spanning.RealWhp

namespace Spanning.Out
open Finset Shuffle Levels Random
variable {n k d : ℕ}

def extra (n : ℕ) := Nat.clog 2 n*94
def trials (n : ℕ) := Nat.clog 2 n*100+7

def depth (I : Input n) (d k : ℕ) :=
  (k+1)*(∑ v, min d (I.degree v))

def roll (I : Input n) (d k : ℕ) : Code (Runs n (k+1)) :=
  tossRanks I k (fun _ => d) fun z => .stop (some z)

theorem roll_depth (I : Input n) (d k : ℕ) :
    Program.budget (Nat.clog 2 n) (roll I d k) (depth I d k) := by
  have wide := Nat.le_pow_clog (by decide : 1 < 2) n
  unfold roll depth tossRanks
  rw [show (k+1)*(∑ v, min d (I.degree v)) =
    0+(List.finRange (k+1)).length*(∑ v, min d (I.degree v)) by simp]
  refine issue_bound (fun _ => deal I (fun _ => d)) (fun a => .stop (some a)) (b := 0)
    (fun _ f _ h => deal_depth I _ wide f h) (fun _ => trivial)
    (List.finRange (k+1)) (fun _ _ => [])

theorem depth_cap (I : Input n) (d k : ℕ) :
    depth I d k ≤ (k+1)*(n*min d n) := by
  apply Nat.mul_le_mul_left
  have u := sum_le_sum (s := univ) fun v _ => min_le_min_left d (I.degree_small v).le
  simpa [Vertex] using u

theorem depth_fits (I : Input n) (d : ℕ) (hn : 2 ≤ n) :
    n^94*depth I d (extra n) ≤ 2^trials n := by
  have small : extra n+1 ≤ 95*n := by
    have a : Nat.clog 2 n ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      Nat.lt_two_pow_self.le
    unfold extra
    omega
  have a := (depth_cap I d (extra n)).trans
    (Nat.mul_le_mul small (Nat.mul_le_mul_left n (min_le_right d n)))
  calc
    _ ≤ n^94*(95*n*(n*n)) := Nat.mul_le_mul_left _ a
    _ = n^97*95 := by ring
    _ ≤ n^100*2^7 := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by decide)) (by decide)
    _ ≤ (2^Nat.clog 2 n)^100*2^7 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _)
    _ = _ := by rw [trials,pow_add,pow_mul]

theorem depth_error (I : Input n) (d : ℕ) (hn : 2 ≤ n) :
    1/((n^94:ℕ):ℚ)+(depth I d (extra n):ℚ)/2^trials n ≤ 1/((n^93:ℕ):ℚ) := by
  have a : (0:ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  push_cast
  have e : (depth I d (extra n):ℚ)/2^trials n ≤ 1/(n:ℚ)^94 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast depth_fits I d hn
  apply le_trans (add_le_add_right e _)
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ (n:ℚ) 93,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn : (1:ℚ)+1 ≤ n) (by positivity)

end Spanning.Out
