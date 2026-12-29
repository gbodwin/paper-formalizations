import EpicFail.Five

/-! Exponent comparison for the deduction of Corollary 1.5 from Theorem 1.4.
This module alone makes no graph existence assertion. -/
namespace EpicFail.Odd
variable {n f k m C b : ℕ}

def Budget (n f k m b : ℕ) :=
  n^(k+1) ≤ b^k ∧ n^(k+3)*f^k ≤ b^(k+2) ∧ n^(k+2)*f^m ≤ b^(k+1) ∧ n*f ≤ b

theorem term {a t z : ℕ} (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hc : 1 ≤ C)
    (hf : f^(k*m) ≤ C^(k*m)*n) (hb : n^(k+1) ≤ b^k) (ht : t ≤ z)
    (ha : a*(k*m)+t ≤ (k+1)*(z*m)) : n^a*f^t ≤ (C*b)^z := by
  have le : (n^a*f^t)^(k*m) ≤ ((C*b)^z)^(k*m) := by
    calc
      _ = n^(a*(k*m))*(f^(k*m))^t := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,
          Nat.mul_comm t]
      _ ≤ n^(a*(k*m))*(C^(k*m)*n)^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf _)
      _ = C^((k*m)*t)*n^(a*(k*m)+t) := by rw [mul_pow,← pow_mul,pow_add]; ring
      _ ≤ C^((k*m)*z)*n^((k+1)*(z*m)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hc (Nat.mul_le_mul_left _ ht))
          (Nat.pow_le_pow_right hn ha)
      _ ≤ C^((k*m)*z)*(b^k)^(z*m) := by
        rw [pow_mul n]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
      _ = _ := by
        rw [← pow_mul,← pow_mul,mul_pow,Nat.mul_comm (k*m) z,show k*(z*m) = z*(k*m) by ring]
  exact le_of_not_gt fun h => (Nat.pow_lt_pow_left h (Nat.mul_pos hk hm).ne').not_ge le

theorem free (hk : 0 < k) (he : k+1 = 2*m) (hc : 1 ≤ C)
    (hf : f^(k*m) ≤ C^(k*m)*n) (hb : n^(k+1) ≤ b^k) : Budget n f k m (C*b) := by
  by_cases hn : n = 0
  · simp [Budget,hn]
  have hm : 0 < m := by omega
  have pos : 0 < n := by omega
  refine ⟨hb.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hc) _),?_,?_,?_⟩
  · exact term hk hm pos hc hf hb (by omega) (by nlinarith)
  · exact term hk hm pos hc hf hb (by omega) (by nlinarith)
  · simpa using term (a := 1) (t := 1) (z := 1) hk hm pos hc hf hb le_rfl (by nlinarith)

end EpicFail.Odd
