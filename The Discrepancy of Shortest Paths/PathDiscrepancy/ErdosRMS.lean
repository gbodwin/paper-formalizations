import PathDiscrepancy.AffineLines
import PathDiscrepancy.RankInput
import PathDiscrepancy.SquareRMS

/-! Approved §8 scope, arXiv v4 p. 32, lines 17–18. All n line rows
remain, including those made empty by the chosen point restriction. -/
namespace PathDiscrepancy.PointLine
open Finset

theorem erdos (ext : RMS.OrderedRanks.{0,0}) (P : Finset (Line ℝ))
    (S : Finset (ℝ × ℝ)) (d C : ℕ)
    (pos : 0 < P.card) (len : 0 < d)
    (equal : P.card = S.card) (size : P.card ≤ C*d^3)
    (lengths : ∀ i ∈ P, d ≤ (points S i).card ∧ (points S i).card ≤ C*d)
    (degree : ∀ x ∈ S, (through P x x).card ≤ C*d) :
    ∃ Y ⊆ S, (∀ c, P.card^4 ≤ loss C * (RMS.squares P (points S) Y c)^3) ∧
      ∀ b : Y → Bool, P.card^4 ≤ loss C *
        (RMS.squares P (restrict Y (points S)) univ b)^3 :=
  (regular_lines equal size lengths degree).both (RMS.ordered_larsen ext) pos len

/-- The upper estimate in Residue.square eventually contradicts any
fixed positive ordinary lower constant on the full square. -/
theorem obstruction {m n M B K : ℕ} (size : n = m^12) (large : B*K^3 < m^3)
    (mass : M ≤ n*(K*m^3)) : B*M^3 < n^4 := by
  have pos : 0 < m^3 := (Nat.zero_le _).trans_lt large
  have p : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at pos
  subst n
  calc
    _ ≤ B*(m^12*(K*m^3))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mass _)
    _ = B*K^3*m^45 := by ring
    _ < m^3*m^45 := Nat.mul_lt_mul_of_pos_right large (Nat.pow_pos p)
    _ = _ := by ring

end PathDiscrepancy.PointLine
