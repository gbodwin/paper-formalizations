import Amplification.AllSizes
namespace Extension
open scoped Classical

def width (q A K C : ℕ) := (K + C*A^q)*2^q

/-- Round from the target budgets, simultaneously in order and in requests.
The exponent q is k+1 for pairs and k for terminals. -/
theorem scale {k q A K C d N X : ℕ} (hk : 0 < k)
    (ha : 0 < A) (hc : 0 < C) (hd : 0 < d)
    (large : A*d^k ≤ N) (many : K*d^q ≤ X) (cap : X^k ≤ C*N^q) :
    ∃ s n : ℕ, d ≤ s ∧ s ≤ n ∧
      A*(n*s^(k-1)) ≤ N ∧ N ≤ 2*A*(n*s^(k-1)) ∧
      K*s^q ≤ X ∧ X ≤ width q A K C*s^q := by
  let bad (t : ℕ) := N < A*t^k ∨ X < K*t^q
  have ex : ∃ t, bad t := by
    refine ⟨N+1,Or.inl ?_⟩
    have h : N+1 ≤ (N+1)^k := by simpa using Nat.pow_le_pow_right (Nat.succ_pos N) hk
    exact h.trans (Nat.le_mul_of_pos_left _ ha)
  let t := Nat.find ex
  have ht : bad t := Nat.find_spec ex
  have ht' : d < t := by
    by_contra! h
    rcases ht with h₁|h₂
    · exact (not_lt_of_ge ((Nat.mul_le_mul_left A (Nat.pow_le_pow_left h k)).trans large)) h₁
    · exact (not_lt_of_ge ((Nat.mul_le_mul_left K (Nat.pow_le_pow_left h q)).trans many)) h₂
  let s := t-1
  have hds : d ≤ s := by unfold s; omega
  have hs : 0 < s := hd.trans_le hds
  have good : ¬bad s := Nat.find_min ex (show s < t by unfold s; omega)
  have hsn : A*s^k ≤ N := le_of_not_gt (fun h => good (.inl h))
  have hsx : K*s^q ≤ X := le_of_not_gt (fun h => good (.inr h))
  let B := A*s^(k-1)
  have hb : 0 < B := Nat.mul_pos ha (Nat.pow_pos hs)
  let n := N/B
  have sn : s ≤ n := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    rw [Amplification.power hk s] at hsn
    unfold B
    rwa [mul_left_comm]
  refine ⟨s,n,hds,sn,?_,?_,hsx,?_⟩
  · rw [mul_left_comm]
    exact Nat.div_mul_le_self N B
  · have h : N < n*B+B := Nat.lt_div_mul_add hb
    have hh : B ≤ n*B := Nat.le_mul_of_pos_left _ (hs.trans_le sn)
    calc
      N ≤ 2*(n*B) := by omega
      _ = _ := by unfold B; ring
  · have up : X ≤ (K+C*A^q)*t^q := by
      rcases ht with h|h
      · have h' : X^k ≤ C*A^q*(t^q)^k := by
          apply (cap.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left h.le q))).trans
          rw [mul_pow,← pow_mul,mul_comm k q,pow_mul,mul_assoc]
        apply (Nat.pow_le_pow_iff_left hk.ne').mp
        rw [mul_pow]
        have h0 : 0 < C*A^q := Nat.mul_pos hc (Nat.pow_pos ha)
        have h1 : C*A^q ≤ (C*A^q)^k := by simpa using Nat.pow_le_pow_right h0 hk
        exact h'.trans (Nat.mul_le_mul_right _ (h1.trans
          (Nat.pow_le_pow_left (Nat.le_add_left ..) k)))
      · exact h.le.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
    have hts : t ≤ 2*s := by unfold s; omega
    exact (up.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hts q))).trans_eq
      (by rw [mul_pow,← mul_assoc]; rfl)
end Extension
