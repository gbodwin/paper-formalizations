import Hierarchy.PowerRatio
set_option autoImplicit false
namespace Hierarchy.Upper
variable {V : Type} {G S : Graph V} {x y : V} {ℓ K R n b : ℕ}

namespace Peel
def fits (ℓ b n : ℕ) := 48*n + (b-4*ℓ)^2 ≤ b^2
def step (ℓ b n : ℕ) := min n (min ℓ ((b+3)/4))

theorem start (h : n ≤ ℓ^2) : fits ℓ (8*ℓ) n := by
  rw [fits,show 8*ℓ-4*ℓ = 4*ℓ by omega]
  nlinarith

theorem enough (h : fits ℓ b n) (hn : 0 < n) : 6 ≤ b := by
  unfold fits at h
  by_contra! e
  nlinarith [Nat.zero_le ((b-4*ℓ)^2)]

theorem advance (h : fits ℓ b n) (hb : 6 ≤ b) :
    fits ℓ (b-6) (n-step ℓ b n) := by
  let t := step ℓ b n
  have le : t ≤ n := min_le_left _ _
  change fits ℓ (b-6) (n-t)
  unfold fits at *
  by_cases e : t = n
  · rw [e,Nat.sub_self,mul_zero,zero_add]
    exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have small : (b-6-4*ℓ)^2 ≤ (b-4*ℓ)^2 :=
    Nat.pow_le_pow_left (by omega) _
  have diff : b^2+36 = (b-6)^2 + 12*b := by
    have k : b-6+6 = b := by omega
    calc
      _ = (b-6+6)^2+36 := by rw [k]
      _ = (b-6)^2 + 12*(b-6+6) := by ring
      _ = _ := by rw [k]
  by_cases low : b ≤ 4*ℓ
  · have : b ≤ 4*t := by unfold t step at *; omega
    omega
  have eq : t = ℓ := by unfold t step at *; omega
  have gain : 12*b + (b-6-4*ℓ)^2 ≤ (b-4*ℓ)^2 + 48*ℓ + 36 := by
    by_cases k : b ≤ 4*ℓ+6
    · rw [show b-6-4*ℓ=0 by omega]
      have u := sq_nonneg ((6:ℤ) - (↑(b-4*ℓ) : ℤ))
      have z : 12*(b-4*ℓ) ≤ (b-4*ℓ)^2 + 36 := by
        exact_mod_cast (show 12*(↑(b-4*ℓ) : ℤ) ≤ (↑(b-4*ℓ) : ℤ)^2+36 by linarith)
      omega
    have a : b-4*ℓ = b-6-4*ℓ+6 := by omega
    rw [a]
    nlinarith [show b=b-6-4*ℓ+6+4*ℓ by omega]
  omega
end Peel
end Hierarchy.Upper
