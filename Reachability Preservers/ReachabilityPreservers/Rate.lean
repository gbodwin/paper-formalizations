import ReachabilityPreservers.Algorithms
namespace ReachabilityPreservers

/-- Integral form of the log absorption used for arbitrary positive slack. -/
theorem log_absorb {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    (bits n)^d ≤ d^d*n := by
  let b := Nat.log 2 n
  have h : b+1 ≤ d*(b/d+1) := by
    have z : b < b/d*d+d := Nat.lt_div_mul_add hd
    rw [mul_comm,add_mul,one_mul]
    exact z
  calc
    _ ≤ (d*2^(b/d))^d :=
      Nat.pow_le_pow_left (h.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)) _
    _ = d^d * 2^(d*(b/d)) := by rw [mul_pow,← pow_mul,mul_comm (b/d)]
    _ ≤ d^d * 2^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _))
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')

def coefficient (d A : ℕ) := 128^d * (15^d*(A + d^d))^7

theorem absorb {n k C A d m o : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hk : k^7 ≤ 128*n^4) (ext : C^d ≤ A*n) (size : m ≤ (C+6+8*bits n)*k*o) :
    m^(7*d) ≤ coefficient d A * n^(4*d+7) * o^(7*d) := by
  have b : 1 ≤ bits n := Nat.succ_pos _
  have x : (max C (bits n))^d ≤ (A + d^d)*n := by
    rw [add_mul]
    rcases le_total C (bits n) with h|h
    · rw [max_eq_right h]; exact (log_absorb hn hd).trans (Nat.le_add_left _ _)
    · rw [max_eq_left h]; exact ext.trans (Nat.le_add_right _ _)
  have a : (C+6+8*bits n)^d ≤ 15^d*(A+d^d)*n := by
    apply (Nat.pow_le_pow_left (show C+6+8*bits n ≤ 15*max C (bits n) by omega) _).trans
    rw [mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left _ x
  calc
    _ ≤ ((C+6+8*bits n)*k*o)^(7*d) := Nat.pow_le_pow_left size _
    _ = ((C+6+8*bits n)^d)^7 * (k^7)^d * o^(7*d) := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm d 7]
    _ ≤ (15^d*(A+d^d)*n)^7 * (128*n^4)^d * o^(7*d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left a _) (Nat.pow_le_pow_left hk _))
    _ = _ := by unfold coefficient; rw [mul_pow,mul_pow 128,pow_add,← pow_mul n]; ring

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The ratio exponent is 4/7 + 1/d. The input assumptions explicitly bound
the two successful external outputs at the corresponding slack. -/
theorem theorem_four_ratio (G P : Graph V) (hn : 0 < Fintype.card V) (d : ℕ) (hd : 0 < d) :
    let n := Fintype.card V
    ∃ k : ℕ, 0 < k ∧ n^4 ≤ k^7 ∧ k^7 ≤ 128*n^4 ∧
      ∃ J, Preserves G J (thick G P k) ∧
      ∀ H A B C a, SteinerOptimal G P H → ThinOK G P A k → C^d ≤ a*n →
        A.card ≤ C*k*H.card →
        (H.card^7 < n^5 → Preserves G B P ∧ B.card ≤ C*k*H.card) →
        Preserves G (better G P B (A ∪ J)) P ∧
        (better G P B (A ∪ J)).card^(7*d) ≤ coefficient d a * n^(4*d+7) * H.card^(7*d) := by
  obtain ⟨k,hk,lo,hi,J,h,u⟩ := theorem_four_finite G P hn
  refine ⟨k,hk,lo,hi,J,h,fun H A B C a o t e b l => ?_⟩
  obtain ⟨p,w⟩ := u H A B C o t b l
  exact ⟨p,absorb hn hd hi e w⟩
end ReachabilityPreservers
