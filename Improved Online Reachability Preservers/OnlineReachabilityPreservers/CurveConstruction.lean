import OnlineReachabilityPreservers.CurveWitness
import OnlineReachabilityPreservers.FlexibleQuadraticBudgetCells
import OnlineReachabilityPreservers.FlexibleHermitianBudgetCells

/-! The two orientations of each finite field family. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.Curve

/-- The exponent of the common step is s = i+j. The layers have
capacity q^i and the slopes have capacity q^j before reversal. -/
def Shape (s c i j : ℕ) : Prop :=
  (s = 3 ∧ c = 2 ∧ i = 1 ∧ j = 2) ∨ (s = 3 ∧ c = 2 ∧ i = 2 ∧ j = 1) ∨
  (s = 5 ∧ c = 7 ∧ i = 2 ∧ j = 3) ∨ (s = 5 ∧ c = 7 ∧ i = 3 ∧ j = 2)

theorem supply_field (F : Type*) [Field F] [Fintype F] {q s c i j : ℕ}
    (card : Fintype.card F = q) (shape : Shape s c i j) :
    Supply (q^i) (q^j) (q^s) := by
  subst q
  intro w d long many fits cap
  rcases shape with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact quadratic_full_three_rows_at_total_degree F long many (.inl ⟨by simpa using fits, cap⟩)
  · exact quadratic_full_three_rows_at_total_degree F long many (.inr ⟨fits, by simpa using cap⟩)
  · exact hermitian_full_three_rows_at_total_degree F long many (.inl ⟨fits, cap⟩)
  · exact hermitian_full_three_rows_at_total_degree F long many (.inr ⟨fits, cap⟩)

private theorem parameters {s c i j : ℕ} (shape : Shape s c i j) :
    ((3*s = 9 ∧ c = 2) ∨ (3*s = 15 ∧ c = 7)) ∧
    s = i+j ∧ 0 < s ∧ i ≠ 0 ∧ j ≠ 0 ∧ c ≤ 8 ∧
    512*c^(s+i) ≤ 2^(s+i)*3^(3*s) ∧ 512*c^i ≤ 2^i*8^s ∧
    512*c^(s+j) ≤ 2^(s+j)*3^(3*s) ∧ 512*c^j ≤ 2^j*8^s := by
  rcases shape with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    decide

/-- Apply both axis comparisons to the same field order, then construct
the regular witness using the requested orientation. -/
theorem comparison {n p s c i j : ℕ} (shape : Shape s c i j)
    (large : 500000^(3*s) ≤ n*p)
    (nAxis : n^(s+j) ≤ 512*p^(s+i)) (pAxis : p^(s+i) ≤ 512*n^(s+j)) :
    Quarter n p := by
  have positive : 0 < n*p := (show 0 < 500000^(3*s) by positivity).trans_le large
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at positive)
  have hp : 0 < p := Nat.pos_of_ne_zero (by intro h; simp [h] at positive)
  obtain ⟨order, sum, pos, iPos, jPos, hc, n₁, n₂, p₁, p₂⟩ := parameters shape
  obtain ⟨r, t, prime, ext, big, lo, hi⟩ := field order large
  let q := r^t
  let _ : Fact (Nat.Prime r) := ⟨prime⟩
  let F := GaloisField r t
  let _ : Fintype F := Fintype.ofFinite F
  have card : Fintype.card F = q :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card r t (by omega))
  obtain ⟨capN, cubeN⟩ := axis sum pos hn nAxis lo n₁ n₂
  have reverseLo : 2*(p*n) ≤ c*q^(3*s) := by rw [Nat.mul_comm p n]; exact lo
  obtain ⟨capP, cubeP⟩ := axis (show s = j+i by omega) pos hp pAxis reverseLo p₁ p₂
  have exp : q^(3*s) = (q^s)^3 := by rw [Nat.mul_comm 3, pow_mul]
  have low : n*p ≤ 4*(q^s)^3 := by
    rw [← exp]
    have h := lo.trans (Nat.mul_le_mul_right (q^(3*s)) hc)
    omega
  refine witness positive (by rw [← pow_add, ← sum]) ?_ ?_ low ?_ capN capP cubeN cubeP
    (supply_field F card shape)
  · exact big.trans (Nat.le_self_pow iPos _)
  · exact big.trans (Nat.le_self_pow jPos _)
  · rw [← exp]
    exact hi

end OnlineReachabilityPreservers.Curve
