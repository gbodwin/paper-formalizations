import Spanning.KPay

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Bounds State Finset
variable {n L R k : ℕ}

theorem sample_fee (h : Limits n L R) (kp : 1 ≤ k) :
    sampleFee n L k ≤ 22000000*k*L^3 := by
  have lp := h.basic.1
  have c : coinCost L ≤ 1400000*L^3 := by
    calc
      _ ≤ (5200*L)*(128*L)*(L+L) := by
        unfold coinCost Single.depth Single.budget
        gcongr
        omega
      _ = 1331200*L^3 := by ring
      _ ≤ _ := by omega
  have u : 1 ≤ L^3 := Nat.one_le_pow _ _ lp
  have w : L ≤ L^3 := Nat.le_self_pow (by decide) L
  have q : scanPrice n k ≤ k*(48*L^3) := by
    rw [scanPrice,← h.lg]
    have a := Nat.mul_le_mul_left k (show 10*L+13+25 ≤ 48*L^3 by omega)
    rw [Nat.mul_add k _ 25] at a
    omega
  have p : L^3 ≤ k*L^3 := Nat.le_mul_of_pos_left _ kp
  rw [sampleFee,drawCost,show 22000000*k*L^3 = 22000000*(k*L^3) by ring]
  rw [show k*(48*L^3) = 48*(k*L^3) by ring] at q
  omega

theorem unit_fee (h : Limits n L R) (kp : 1 ≤ k) :
    unitFee n L (k*R) (L*99) k ≤ 6600000000*k^2*R*L^4 := by
  have lp := h.basic.1
  have rp := h.rp
  have a : Single.scale n L ≤ 660*L^2 := by
    rw [Single.scale,height,← h.lg]
    calc
      _ ≤ (15*L)*(44*L) := by gcongr <;> omega
      _ = _ := by ring
  have b : L^2 ≤ k^2*R*L^4 := by
    calc
      _ = 1^2*1*L^2 := by ring
      _ ≤ _ := by gcongr; omega
  have t := Nat.mul_le_mul_left (3*(k*R)*(L*99)) (sample_fee h kp)
  rw [show 3*(k*R)*(L*99)*(22000000*k*L^3) = 6534000000*(k^2*R*L^4) by ring] at t
  rw [unitFee,show 6600000000*k^2*R*L^4 = 6600000000*(k^2*R*L^4) by ring]
  omega

end Spanning.CertRead
