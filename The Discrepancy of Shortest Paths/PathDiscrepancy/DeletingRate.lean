import PathDiscrepancy.Dyadic
import PathDiscrepancy.Upper

/-! Appendix B. If the retained set has y vertices, a hard row has
absolute imbalance at most y. This forces y to grow and bounds the old
logarithm in terms of the new one. -/
namespace PathDiscrepancy.Shortcuts
open Finset

theorem answer_bound {V : Type*} [DecidableEq V] [Fintype V] (A : Finset V) (c : V → Bool) :
    (linearAnswer univ A c).natAbs ≤ Fintype.card V := by
  rw [linearAnswer_eq,univ_inter]
  have h : ∀ S : Finset V, (∑ i ∈ S, sign (c i)).natAbs ≤ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi]
      have t : (sign (c i)).natAbs = 1 := by cases e : c i <;> decide
      exact (Int.natAbs_add_le _ _).trans (by omega)
  exact (h A).trans (card_le_univ A)

theorem size_scale {j n y : ℕ} (big : 320 ≤ j) (exp : 2^(j-1) ≤ n)
    (low : n ≤ 2^68*j^2*y^4) : 2^(j/16) ≤ y := by
  have q : 32 ≤ j/4 := by omega
  have lim : j ≤ 2^(j/4) := by
    have a : 4096*(j/4) ≤ 2^(j/4) := (Grid.Dyadic.large q).1
    omega
  have h : j^2 ≤ 2^(j/2) := by
    refine (Nat.pow_le_pow_left lim _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have a : (2:ℕ)^68*2^(j/2)*(2^(j/16))^4 ≤ 2^(j-1) := by
    rw [← pow_add,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b := a.trans (exp.trans (low.trans (Nat.mul_le_mul_right (y^4) (Nat.mul_le_mul_left (2^68) h))))
  have r := Nat.le_of_mul_le_mul_left b (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  by_contra! lt
  exact (Nat.pow_lt_pow_left lt (by decide : 4 ≠ 0)).not_ge r

theorem rate {j n y g t : ℕ} (big : 320 ≤ j) (scale : g ≤ j)
    (le : y ≤ n) (low : n ≤ 2^68*g^2*t^4) :
    y ≤ 2^78*(j/16)^2*t^4 := by
  have a : g ≤ 32*(j/16) := by omega
  apply (le.trans low).trans
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 2))).trans
  exact le_of_eq (by ring)

end PathDiscrepancy.Shortcuts
