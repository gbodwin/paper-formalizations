import Init

namespace Printed

theorem square {k : Nat} (h : 4 ≤ k) : k*k ≤ 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h4 : k = 3
    · subst k; decide
    have ge : 4 ≤ k := by omega
    have a := ih ge
    have b := Nat.mul_le_mul_left k ge
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    omega

/-- For ell = 3k, the log-base-two excess of the printed polynomial
power above its limiting power beats C times ell, after clearing denominators. -/
theorem excess (C k : Nat) (large : 81*C + 4 ≤ k) :
    let l := 3*k
    let A := 3^l
    let B := 2^l
    let D44 := 9*A-6*B
    let D45 := 6*A-4*B
    0 < D44 ∧ 0 < D45 ∧
    9*(5*A-2*B) = 5*D44+12*B ∧
    2*(3*A-B) = D45+2*B ∧
    C*l*(3*D44) < 4*B*B ∧ C*l*D45 < B*B := by
  let l := 3*k
  let A := 3^l
  let B := 2^l
  have p : 0 < A := Nat.pow_pos (by decide)
  have le : B ≤ A := Nat.pow_le_pow_left (by decide) _
  have core : C*l*(27*A) < B*B := by
    have q : 81*C*k < 2^k := by
      have a := Nat.mul_lt_mul_of_pos_right (show 81*C < k by omega) (by omega : 0 < k)
      exact Nat.lt_of_lt_of_le a (square (by omega))
    have e : C*l*(27*A) = 81*C*k*A := by
      unfold l
      rw [show 81 = 3*27 by decide]
      ac_rfl
    rw [e]
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right q p)
    unfold A B l
    rw [Nat.pow_mul, Nat.pow_mul 2 3, ← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have small : 3*(9*A-6*B) ≤ 27*A := by omega
  have tiny : 6*A-4*B ≤ 27*A := by omega
  refine ⟨by change 0 < 9*A-6*B; omega,?_,?_,?_,?_,?_⟩
  · change 0 < 6*A-4*B
    omega
  · change 9*(5*A-2*B) = 5*(9*A-6*B)+12*B
    omega
  · change 2*(3*A-B) = 6*A-4*B+2*B
    omega
  · apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (C*l) small)
    apply Nat.lt_of_lt_of_le core
    change B*B ≤ 4*B*B
    rw [Nat.mul_assoc 4]
    omega
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (C*l) tiny) core

end Printed
#print axioms Printed.excess
