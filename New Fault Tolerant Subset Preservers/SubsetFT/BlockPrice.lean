import SubsetFT.OrientationGap
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

/-- The charge for a block of L faults and k targets, all using one
deletion set. The three connector slots include a possible re-entry. -/
def rate (N p : Nat) := 15*N*p.sqrt

theorem price {b p : Nat} (hp : 0 < p) (fit : p ≤ N*N)
    (h : b*p.sqrt ≤ N*p.sqrt*p.sqrt + 2*(p*N) + p*3*p.sqrt) :
    b ≤ rate N p := by
  let D := p.sqrt
  have lo : D*D ≤ p := Nat.sqrt_le p
  have hi : p < (D+1)*(D+1) := Nat.lt_succ_sqrt p
  have pd : 0 < D := by
    apply Nat.lt_of_not_ge
    intro z
    rw [Nat.eq_zero_of_le_zero z] at hi
    omega
  have p4 : p ≤ 4*(D*D) := by
    have := Nat.mul_self_le_mul_self_iff.mpr (show D+1 ≤ 2*D by omega)
    rw [Nat.mul_mul_mul_comm 2 D 2 D] at this
    omega
  have pn : p ≤ 2*N*D := by
    by_cases big : 2*D ≤ N
    · apply Nat.le_trans p4
      exact Nat.le_trans (Nat.le_of_eq (show 4*(D*D) = 2*(2*D)*D by
        rw [← Nat.mul_assoc 2 2]; ac_rfl)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 big))
    exact Nat.le_trans fit (Nat.le_trans (Nat.mul_le_mul_left N (Nat.le_of_not_ge big))
      (Nat.le_of_eq (by ac_rfl)))
  have c1 : 2*(p*N) ≤ 4*(N*D*D)*2 := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right N p4))
    exact Nat.le_of_eq (by ac_rfl)
  have c2 : p*3*D ≤ 6*(N*D*D) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ pn))
    rw [show 6 = 2*3 by decide]; exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_of_mul_le_mul_right _ pd
  change b*D ≤ 15*N*D*D
  rw [Nat.mul_assoc 15,Nat.mul_assoc 15]
  change b*D ≤ N*D*D + 2*(p*N) + p*3*D at h
  omega
end SubsetFT.Costs
