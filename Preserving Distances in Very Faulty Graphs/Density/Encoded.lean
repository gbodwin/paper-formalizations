import Density.Scalar
namespace VeryFaulty.Unit.Density.Scalar
open Finset
variable {I J C U : Type} [Fintype I] [Fintype J] [Fintype U] {D h M : ℕ}

def factor (B : ℕ) := (2^(2*B))^(2*B+4)

theorem amplify {l a k n p m : ℕ} (ha : 0 < a) (hl : 0 < l) (hk : 0 < k)
    (large : 8^(2*(a*(2*l))) < n) (room : k^(2*l+1) ≤ n)
    (many : n^(l+1) ≤ p^l) (count : ∀ b, p ≤ b*m → p ≤ (4*b)^a*(k*n)) :
    n*m^(2*(a*(2*l))) < p^(2*(a*(2*l))) := by
  have lower := Nat.le_mul_of_pos_left n hk
  have enough : (k*n)^(2*l+1) ≤ p^(2*l) := by
    rw [mul_pow]
    calc
      _ ≤ n*n^(2*l+1) := Nat.mul_le_mul_right _ room
      _ = (n^(l+1))^2 := by rw [← pow_succ',← pow_mul]; congr 1; ring
      _ ≤ (p^l)^2 := Nat.pow_le_pow_left many _
      _ = _ := by rw [← pow_mul,mul_comm l]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ lower)
    (loss ha (Nat.mul_pos (by decide) hl) (large.trans_le lower) enough count)

/-- AB16 Appendix integer encoding. A start has base-(h+1)M digits,
and a direction has digits at most M. The two coordinate strings
together have fixed squared norm. Only scalar locations need fit. -/
theorem encoded (hh : 1 < h) (R : I → J → Prop) (x : I ↪ Dig D) (t : J ↪ C × ℕ × ℕ)
    (a : I → J → Dig D) (lab : I → J → U) (r : ℤ)
    (start : ∀ i k, x i k < (h+1)*M) (direction : ∀ i j, R i j → ∀ k, a i j k ≤ M)
    (sphere : ∀ i j, R i j → sq (vec (a i j)) = r)
    (ends : ∀ i j, R i j → code ((h+1)*M) (line (x i) (a i j) h) = (t j).2)
    (read : ∀ i j u v, R i j → R u v → lab i j = lab u v →
      (t j).1 = (t v).1 ∧ code ((h+1)*M) (line (x i) (a i j) 1) =
        code ((h+1)*M) (line (x u) (a u v) 1))
    {n l B : ℕ} (dim : D ≤ B) (hl : 0 < l) (space : Fintype.card U ≤ n)
    (large : 8^(2*((2*B+4)*(2*l))) < n) (room : (factor B)^(2*l+1) ≤ n)
    (many : n^(l+1) ≤ (Fintype.card I*Fintype.card J)^l) :
    n*(mass R univ)^(2*((2*B+4)*(2*l))) <
      (Fintype.card I*Fintype.card J)^(2*((2*B+4)*(2*l))) := by
  apply amplify (by omega) hl (by unfold factor; positivity) large room many
  intro b dense
  have step := scalarBound R x t a lab hh r sphere (fun i j e =>
    noOverflow _ _ (start i) (direction i j e) le_rfl) ends read dense
  apply step.trans
  have z : (4*b)^(2*B+4)*(factor B*n) = (4*(b*2^(2*B)))^(2*B+4)*n := by
    unfold factor
    rw [← mul_assoc,← mul_pow,mul_assoc 4]
  rw [z]
  apply Nat.mul_le_mul _ space
  by_cases zero : b = 0
  · simp [zero]
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left b
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 2 dim)))) _)
  exact Nat.pow_le_pow_right (by positivity) (by omega)
end VeryFaulty.Unit.Density.Scalar
