import Remark29
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


namespace Drift
theorem ample (hl : 2≤l) (h : ℕ) :
    2*(2^h+1)*((l+1)^h*(h+2)) ≤ (l+2)^(2*h+3) := by
  have a : 2^h+1 ≤ 2^(h+1) := by rw [pow_succ];have : 0<2^h := (by positivity);omega
  have b : h+2 ≤ 2^(h+1) := Nat.lt_pow_self (by decide)
  calc
    _ ≤ 2*2^(h+1)*((l+2)^h*2^(h+1)) := Nat.mul_le_mul
          (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) b)
    _ = (l+2)^h * (2*4^(h+1)) := by rw [show (4:ℕ)=2^2 by decide,←pow_mul,pow_mul'];ring
    _ ≤ (l+2)^h * ((l+2)*(l+2)^(h+1)) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))
    _ = (l+2)^(2*h+2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem growing (hl : 2≤l) (hh : 0<h) :
    distant (Radix.dense (h:=h) hl (le_refl ((l+2)^(2*h+3)))) (2*l-1) (2^h) :=
  family hl hh (one_lt_pow₀ (by omega) (by omega)) le_rfl (ample hl h)
end Drift
end Tower
end
