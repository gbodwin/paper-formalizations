import Spanning.KQuality

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Bounds State Finset
variable {n L R : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

/-- The resolution floor has no effect on the per-bucket integer target. -/
theorem resolution_allowance (ep : 0 < ε) (lp : 0 < L) (n : ℕ) :
    allowance (resolution ε n) n L = allowance ε n L := by
  by_cases h : 1/((n:K)+1) ≤ ε
  · rw [resolution,max_eq_left h]
  have one : (1 : K) ≤ L := by exact_mod_cast lp
  have lo : (0:K) < n+1 := by positivity
  have b : (1/((n:K)+1))*n/L < 1 := by
    rw [div_lt_iff₀ (by exact_mod_cast lp : (0:K) < L),one_mul,one_div,← div_eq_inv_mul]
    exact lt_of_lt_of_le ((div_lt_iff₀ lo).mpr (by rw [one_mul];exact lt_add_one _)) one
  have a : ε*n/L < 1 := lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_of_not_ge h) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) b
  have small {x : K} (p : 0 < x) (lt : x*n/L < 1) : allowance x n L = 0 := by
    have t := (allowance_le p n L).trans_lt lt
    have c : allowance x n L < 1 := by exact_mod_cast t
    omega
  rw [resolution,max_eq_right (le_of_not_ge h),small (div_pos zero_lt_one lo) b,small ep a]

open Classical in
theorem ideal_loss (I : Input n) (k : ℕ) (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    Dice.prob (fun zs => ¬successK I.graph ε L k zs)
      (experiment I.graph L R (L*99) k) ≤ (k:ℚ)/n^97 := by
  intro L R
  have h := limits_for hn ep
  have lp : 0 < L := h.basic.1
  have p := resolution_range hn ep es
  have e : Fintype.card (Vertex n) = n := Fintype.card_fin _
  have t := rounded (V := Vertex n) p.1 p.2 lp (e.le.trans h.basic.2.2.1)
  rw [e,resolution_allowance ep lp] at t
  have c := all_stages t I.graph (L*99) k
  rw [e] at c
  let d := experiment I.graph L R (L*99) k
  let bad := fun zs => ¬successK I.graph ε L k zs
  let fail := fun zs => ¬Excellent L (allowance ε n L) I.graph k zs
  have imp : ∀ zs, bad zs → fail zs := by
    intro zs no ok
    have q : Excellent L (allowance ε (Fintype.card (Vertex n)) L) I.graph k zs := by
      simpa only [e] using ok
    exact no (q.quality ep lp)
  have le : Dice.prob bad d ≤ Dice.prob fail d := by
    generalize d = y
    induction y with
    | done x =>
      by_cases b : bad x
      · simp [Dice.prob,b,imp x b]
      · simp only [Dice.prob,b,ite_false];split <;> norm_num
    | roll E live next ih =>
      rw [Dice.prob,Dice.prob]
      exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => ih i) (Nat.cast_nonneg _)
  have np : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le.trans
  rw [le_div_iff₀ (by positivity)]
  have dy : ((n+L : ℕ):ℚ)*(n:ℚ)^97 ≤ ((2^(L*99):ℕ):ℚ) := by
    exact_mod_cast dyadic_budget hn h.basic.2.1 h.basic.2.2.1
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < ((n+L:ℕ):ℚ) by positivity)
  rw [mul_assoc,mul_comm ((n:ℚ)^97),← Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left dy (Dice.prob_unit fail d).1).trans c

end Spanning.CertRead
