import Weighted.Sort

namespace PolynomialVFT.Weighted
variable {k n m U : ℕ}

def depth (n : ℕ) := 2*(Nat.log 2 n+1)

theorem enough (hm : m ≤ n^2) : m ≤ 2^depth n := by
  rw [depth,mul_comm,pow_mul]
  exact hm.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (b:=2) (by decide) n).le _)

/-- No logarithm is hidden in the page 4 estimate. With b = floor(log₂(n)/k),
1 + log₂(n) rounded down is at most k·2^b, and n·2^b is at most U. -/
theorem absorb (hk : 1 ≤ k) (hu : n^(k+1) ≤ U^k) :
    (Nat.log 2 n+1)*n ≤ k*U := by
  by_cases hn : n = 0
  · simp [hn]
  let b := Nat.log 2 n / k
  have h1 : Nat.log 2 n+1 ≤ k*(2^b) := by
    apply le_trans (Nat.lt_mul_div_succ (Nat.log 2 n) hk)
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=b))
  have h2 : 2^b*n ≤ U := by
    apply (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp
    rw [mul_pow,← pow_mul]
    have hb := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.div_mul_le_self (Nat.log 2 n) k)).trans (Nat.pow_log_le_self 2 hn)
    exact (Nat.mul_le_mul_right (n^k) hb).trans (by rw [← pow_succ'];exact hu)
  exact (Nat.mul_le_mul_right n h1).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ h2)

theorem budget (hk : 1 ≤ k) (hu : n^(k+1) ≤ U^k) (hm : m ≤ n^2) :
    (6*depth n+1)*m + 4*(n*(2*k)) + (8+4*(2*k))*m ≤ 37*k*n*U := by
  have hn : n ≤ U := by
    by_cases h : n = 0
    · simp [h]
    exact (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp
      ((Nat.pow_le_pow_right (by omega : n > 0) (by omega : k ≤ k+1)).trans hu)
  have hc := Nat.mul_le_mul_right n (absorb hk hu)
  have hb := Nat.mul_le_mul_left n hn
  have ha := Nat.mul_le_mul_left k hb
  have hd := Nat.mul_le_mul_right (n*U) hk
  have he := Nat.mul_le_mul_left k ((show 1 ≤ U ∨ n = 0 by omega).elim
    (fun hh => Nat.le_mul_of_pos_right n hh) (fun hh => by rw [hh,zero_mul]))
  unfold depth
  nlinarith only [hc,hb,ha,hd,he,hm,Nat.mul_le_mul_left k hm,
    Nat.mul_le_mul_left (Nat.log 2 n) hm]

end PolynomialVFT.Weighted
