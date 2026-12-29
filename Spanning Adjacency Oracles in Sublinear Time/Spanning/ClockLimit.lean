import Spanning.WordOracle

namespace Spanning.Memory.Bounds
open Sampling Sampling.Machine Random CPU
variable {n L R : ℕ}

theorem allowance_fits (h : Limits n L R) : Fits L (allowance n L R) := by
  obtain ⟨lp,ls,nn,rs⟩ := h.basic
  have l := ls.trans nn
  have v : envelope n L R ≤ 64000*n*L^3*R := by
    rw [h.lg]
    exact envelope_nat h.nLarge h.rp
  have e : envelope n L R ≤ 128000*(2^L)^6 := by
    apply v.trans
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 64000 nn)
      (Nat.pow_le_pow_left l 3)) rs).trans_eq
    ring
  have u : 1 ≤ (n+L)*L := Nat.mul_pos (by omega) lp
  have m : 5*verticesTried n L R ≤ verticesTried n L R*(2*L+5) := by
    rw [Nat.mul_comm 5]
    exact Nat.mul_le_mul_left _ (by omega)
  have d : 5*verticesTried n L R+1 ≤ envelope n L R := by
    unfold envelope
    omega
  have t : allowance n L R ≤ 770304000*(2^L)^8 := by
    have b : rate L ≤ 321*(2^L)^2 := by
      have y : 2^L ≤ (2^L)^2 := by simpa using
        (Nat.pow_le_pow_right (Nat.two_pow_pos L) (by decide : 1 ≤ 2))
      unfold rate reserve
      omega
    unfold allowance Random.bits
    apply (Nat.add_le_add (Nat.mul_le_mul b (Nat.mul_le_mul_left 2 e))
      (Nat.mul_le_mul_left 21 (Nat.mul_le_mul (d.trans e)
        (Nat.mul_le_mul (Nat.add_le_add l l) (Nat.mul_le_mul_left 128 l))))).trans_eq
    ring
  apply smaller _ t
  unfold Fits width
  rw [pow_add,Nat.mul_comm 8,pow_mul]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

end Spanning.Memory.Bounds
