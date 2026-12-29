import Spanning.StageDraw

namespace Spanning.Stage
open Scan Multi Color Random Shuffle Finset
variable {n l r j k : ℕ} {I : Input n}

theorem depth_small (hn : 1 < n) (I : Input n) (l k : ℕ) :
    n^95*depth I l k ≤ 2^(100*Nat.clog 2 n) := by
  have b : depth I l k ≤ n^4 := by
    have u := Nat.mul_le_mul_left n (min_le_right k n)
    have v := Nat.mul_le_mul_left n (min_le_right (prefixCount I l) n)
    have a := Nat.mul_le_mul_right n hn
    have c := Nat.mul_le_mul_right (n*n) (Nat.mul_le_mul hn hn)
    rw [show n^4 = n*n*(n*n) by ring]
    unfold depth
    omega
  calc
    _ ≤ n^95*n^4 := Nat.mul_le_mul_left _ b
    _ = n^99 := by rw [← pow_add]
    _ ≤ n^100 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ (2^Nat.clog 2 n)^100 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _
    _ = _ := by rw [← pow_mul,mul_comm]

theorem loss_bound (hn : 1 < n) (I : Input n) (l k : ℕ) :
    1/((n^95:ℕ):ℚ) + (depth I l k:ℚ)/2^(100*Nat.clog 2 n) ≤ 1/((n^94:ℕ):ℚ) := by
  have a : (0:ℚ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  push_cast
  have e : (depth I l k:ℚ)/2^(100*Nat.clog 2 n) ≤ 1/(n:ℚ)^95 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast depth_small hn I l k
  apply le_trans (add_le_add_right e _)
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ (n:ℚ) 94,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn : (1:ℚ)+1 ≤ n) (by positivity)

open Classical in
noncomputable def failed (I : Input n) (m : Mode) (l r j : ℕ) : Option (Data n) → ℚ
| none => 1
| some t => if ∃ p ∈ domain I l, Pass I m l r j p ∧ t = clip I l (2*r*j) p then 0 else 1

open Classical in
theorem ideal_bound (hn : 1 < n) (I : Input n) (m : Mode) (lp : 0 < l) (r : ℕ) :
    let j := 100*Nat.clog 2 n
    Program.ideal (failed I m l r j) (draw I lp (2*r*j)) ≤ 1/((n^95:ℕ):ℚ) := by
  intro j
  rw [draw_law]
  let g := fun p => if Pass I m l r j p then (0:ℚ) else 1
  have b := indicator (alive I lp) _ (Nat.pow_pos (Nat.zero_lt_of_lt hn)) _ g
    (all_ranks I hn lp m r) (fun _ _ => rfl)
  apply le_trans _ b
  unfold expectation
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro p hp
  rw [failed]
  by_cases h : Pass I m l r j p
  · rw [ite_eq_left ⟨p,hp,h,rfl⟩]
    simp [g,h]
  · simp only [g,h,ite_false]
    split <;> norm_num

end Spanning.Stage
