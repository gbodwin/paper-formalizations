import Spanning.KFullTime
import Spanning.KRate

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Bounds State Finset
variable {n L R k : ℕ}

def fixedPart (n L : ℕ) :=
  setupFee n L + 6 + (n+L)*(7*L+21) + L*resetFee n L

theorem fixed_bound (h : Limits n L R) : fixedPart n L ≤ 250*n*L^2 := by
  have lp := h.basic.1
  have ls := h.basic.2.1
  have large := h.nLarge
  have a : 2*n*(12*L+19) ≤ 62*n*L := by
    calc
      _ ≤ 2*n*(31*L) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have b : (n+L)*(7*L+21) ≤ 56*n*L := by
    calc
      _ ≤ (2*n)*(28*L) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have c := Nat.le_mul_of_pos_right n lp
  have d : n*L ≤ n*L^2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have e : L*resetFee n L ≤ 74*n*L^2 := by
    rw [resetFee]
    calc
      _ ≤ L*(74*n*L) := Nat.mul_le_mul_left _ (by rw [Nat.mul_assoc 62] at a; rw [Nat.mul_assoc 74]; omega)
      _ = _ := by ring
  rw [fixedPart,setupFee]
  rw [Nat.mul_assoc 62] at a
  rw [Nat.mul_assoc 56] at b
  rw [Nat.mul_assoc 74] at e
  rw [Nat.mul_assoc 250]
  omega

theorem cap_bound (h : Limits n L R) (kp : 1 ≤ k) :
    k*cap n L R (L*99) k + 4 ≤ 20000000000*n*k^3*R*L^5 := by
  have lp := h.basic.1
  have rp := h.rp
  have large := h.nLarge
  have t : credits L (initial (V := Vertex n)) * unitFee n L (k*R) (L*99) k ≤
      19800000000*(n*k^2*R*L^5) := by
    calc
      _ ≤ (3*L*n)*(6600000000*k^2*R*L^4) :=
        Nat.mul_le_mul ((initial_credit n L).trans (Nat.mul_le_mul_right _ (by omega)))
          (unit_fee h kp)
      _ = _ := by ring
  have p : n*L^2 ≤ n*k^2*R*L^5 := by
    rw [show n*L^2 = n*1^2*1*L^2 by ring]
    gcongr
    omega
  have s : cap n L R (L*99) k ≤ 19900000000*(n*k^2*R*L^5) := by
    have d := fixed_bound h
    rw [fixedPart,Nat.mul_assoc 250] at d
    simp only [cap,balance,State.initial,Nat.sub_zero] at t ⊢
    omega
  have w := Nat.mul_le_mul_left k s
  have pos : 1 ≤ k*(n*k^2*R*L^5) := by
    change 0 < _
    positivity
  rw [show 20000000000*n*k^3*R*L^5 = 20000000000*(k*(n*k^2*R*L^5)) by ring]
  rw [show k*(19900000000*(n*k^2*R*L^5)) = 19900000000*(k*(n*k^2*R*L^5)) by ring] at w
  omega

end Spanning.CertRead
